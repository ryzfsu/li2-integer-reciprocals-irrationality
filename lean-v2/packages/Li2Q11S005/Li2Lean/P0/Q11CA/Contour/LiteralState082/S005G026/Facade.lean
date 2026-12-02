/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.Edges08_08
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

def q11EdgeS005G026082PE : List EV := [q11EdgeS005G026082P00, q11EdgeS005G026082P01, q11EdgeS005G026082P02, q11EdgeS005G026082P03, q11EdgeS005G026082P04, q11EdgeS005G026082P05, q11EdgeS005G026082P06, q11EdgeS005G026082P07, q11EdgeS005G026082P08]
def q11EdgeS005G026082FE : List EV := [q11EdgeS005G026082F00, q11EdgeS005G026082F01, q11EdgeS005G026082F02, q11EdgeS005G026082F03, q11EdgeS005G026082F04]
theorem q11EdgeS005G026082PE_exact : q11PEdges q11EdgeS005G026082X q11EdgeS005G026082Y = q11EdgeS005G026082PE := by
  change [edge (q11EdgeS005G026082X - pinnedEdge 0) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X - pinnedEdge 1) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X - pinnedEdge 2) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X - pinnedEdge 3) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X - pinnedEdge 4) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X - pinnedEdge 5) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X - pinnedEdge 6) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X - pinnedEdge 7) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X - pinnedEdge 8) q11EdgeS005G026082Y] = q11EdgeS005G026082PE
  rw [q11EdgeS005G026082P00_exact, q11EdgeS005G026082P01_exact, q11EdgeS005G026082P02_exact, q11EdgeS005G026082P03_exact, q11EdgeS005G026082P04_exact, q11EdgeS005G026082P05_exact, q11EdgeS005G026082P06_exact, q11EdgeS005G026082P07_exact, q11EdgeS005G026082P08_exact]
  rfl
theorem q11EdgeS005G026082FE_exact : q11FEdges q11EdgeS005G026082X q11EdgeS005G026082Y = q11EdgeS005G026082FE := by
  change [edge (q11EdgeS005G026082X + frequencyEdge 0) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X + frequencyEdge 1) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X + frequencyEdge 2) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X + frequencyEdge 3) q11EdgeS005G026082Y, edge (q11EdgeS005G026082X + frequencyEdge 4) q11EdgeS005G026082Y] = q11EdgeS005G026082FE
  rw [q11EdgeS005G026082F00_exact, q11EdgeS005G026082F01_exact, q11EdgeS005G026082F02_exact, q11EdgeS005G026082F03_exact, q11EdgeS005G026082F04_exact]
  rfl
def q11EdgeS005G026082W : QI := ⟨((-3268214576934196397547490328135657303592499343441681 : Rat) / 1585346830230143424832471040000000000000000000000000), ((-9804643728589387061102039189570199926909221999278167 : Rat) / 4756040490690430274497413120000000000000000000000000)⟩
def q11EdgeS005G026082D : QI := ⟨((16495874070435512689916576072881013902714822329 : Rat) / 6493580616622667468113801379840000000000000000), ((16495874087653716146972567182007510387310048441 : Rat) / 6493580616622667468113801379840000000000000000)⟩
theorem q11EdgeS005G026082WCore_exact : q11WIcore q11EdgeS005G026082X q11EdgeS005G026082PE q11EdgeS005G026082FE q11EdgeS005G026082E0 q11EdgeS005G026082E2 q11LiteralS005G026082FS48 = q11EdgeS005G026082W := by
  exact q11WICore082_exact q11EdgeS005G026082X q11EdgeS005G026082PE q11EdgeS005G026082FE q11EdgeS005G026082E0 q11EdgeS005G026082E2 q11LiteralS005G026082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G026082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G026082X = (Li2Lean.P0.Q11Data.N3.frac (1421624499227348399089) (11811754332707400805000)) := by unfold q11EdgeS005G026082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G026082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12286008973) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (49144035895) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G026082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (46110136051) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (92220272105) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G026082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (127590180521) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (127590180525) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G026082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (152861363337) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (152861363351) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G026082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (166652585695) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (83326292849) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G026082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (168369670959) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (84184835481) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G026082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9871715039) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (157947440629) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G026082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (135639836727) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (67819918375) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G026082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25468648067) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (6367162017) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G026082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-83019806429) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-166039612855) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G026082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (131502628519) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (131502628529) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G026082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (504023039675) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1008046079355) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G026082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2282496970093) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2282496970099) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G026082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3852696072515) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3852696076553) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G026082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11431268943) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-22862537885) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G026082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-156143617171) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-156143617169) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G026082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-159159351283) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-159159351245) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G026082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((12286008973 : Int) * (68719476736) - (6367162017) * (274877906944)) * (274877906944) = (-13182639095) * (274877906944) * (68719476736) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (12286008973) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (6367162017) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-13182639095) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((49144035895 : Int) * (274877906944) - (25468648067) * (1099511627776)) * (1099511627776) = (-52730556373) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (49144035895) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (25468648067) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-52730556373) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13182639095) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-52730556373) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-11431268943 : Int) * (549755813888) - (-156143617169) * (274877906944)) * (549755813888) = (133281079283) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-11431268943) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-156143617169) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (133281079283) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-22862537885 : Int) * (549755813888) - (-156143617171) * (549755813888)) * (274877906944) = (66640539643) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-22862537885) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-156143617171) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (66640539643) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082E0.g q11EdgeS005G026082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (133281079283) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (66640539643) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-13182639095 : Int) * (549755813888) + (133281079283) * (274877906944)) * (549755813888) = (106915801093) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-13182639095) (274877906944)) + (Li2Lean.P0.Q11Data.N3.frac (133281079283) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (106915801093) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-52730556373 : Int) * (274877906944) + (66640539643) * (1099511627776)) * (1099511627776) = (213831602199) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-52730556373) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (66640539643) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (213831602199) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082E0.g q11EdgeS005G026082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (106915801093) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (213831602199) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (6192761055586497753251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((1421624499227348399089 : Int) * (1257187716482548928405104471)) * (6192761055586497753251840000000000000000000000000) = (1787248857879277277283556629707048008537646226919) * (11811754332707400805000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (1421624499227348399089) (11811754332707400805000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1787248857879277277283556629707048008537646226919) (6192761055586497753251840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (774095131948312219156480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((1421624499227348399089 : Int) * (157148464642155793327314923)) * (774095131948312219156480000000000000000000000000) = (223406107351251395824580061299790373318989305147) * (11811754332707400805000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (1421624499227348399089) (11811754332707400805000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (223406107351251395824580061299790373318989305147) (774095131948312219156480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (11811754332707400805000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (11811754332707400805000) ≤ (1421624499227348399089) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (1421624499227348399089) (11811754332707400805000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G026082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1787248857879277277283556629707048008537646226919) (6192761055586497753251840000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (223406107351251395824580061299790373318989305147) (774095131948312219156480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-83019806429 : Int) * (549755813888) - (-22862537885) * (549755813888)) * (8589934592) = (-939957321) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-83019806429) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-22862537885) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-939957321) (8589934592)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-166039612855 : Int) * (274877906944) - (-11431268943) * (1099511627776)) * (1099511627776) = (-120314537083) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-166039612855) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-11431268943) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-120314537083) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F00.g q11EdgeS005G026082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-939957321) (8589934592)), (Li2Lean.P0.Q11Data.N3.frac (-120314537083) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (6192761055586497753251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (6192761055586497753251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((1787248857879277277283556629707048008537646226919 : Int) * (8589934592) + (-939957321) * (6192761055586497753251840000000000000000000000000)) * (6192761055586497753251840000000000000000000000000) = (1109603291541277329923873804694840977287646226919) * (6192761055586497753251840000000000000000000000000) * (8589934592) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (1787248857879277277283556629707048008537646226919) (6192761055586497753251840000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-939957321) (8589934592)) = (Li2Lean.P0.Q11Data.N3.frac (1109603291541277329923873804694840977287646226919) (6192761055586497753251840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (774095131948312219156480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (193523782987078054789120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((223406107351251395824580061299790373318989305147 : Int) * (1099511627776) + (-120314537083) * (774095131948312219156480000000000000000000000000)) * (193523782987078054789120000000000000000000000000) = (34675102890630394877623934237730858443577892693) * (774095131948312219156480000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (223406107351251395824580061299790373318989305147) (774095131948312219156480000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-120314537083) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (34675102890630394877623934237730858443577892693) (193523782987078054789120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G026082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F00.g q11EdgeS005G026082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1109603291541277329923873804694840977287646226919) (6192761055586497753251840000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (34675102890630394877623934237730858443577892693) (193523782987078054789120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (6192761055586497753251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (6192761055586497753251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((1109603291541277329923873804694840977287646226919 : Int) * (2000000000000000000000) + (1693147180559945309417) * (6192761055586497753251840000000000000000000000000)) * (6192761055586497753251840000000000000000000000000) = (6352231252115132041129182678026429410649934866919) * (6192761055586497753251840000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (1109603291541277329923873804694840977287646226919) (6192761055586497753251840000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6352231252115132041129182678026429410649934866919) (6192761055586497753251840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (193523782987078054789120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (193523782987078054789120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((34675102890630394877623934237730858443577892693 : Int) * (1000000000000000000000) + (846573590279972654709) * (193523782987078054789120000000000000000000000000)) * (193523782987078054789120000000000000000000000000) = (198507226658563354602886598420836536013543972693) * (193523782987078054789120000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (34675102890630394877623934237730858443577892693) (193523782987078054789120000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (198507226658563354602886598420836536013543972693) (193523782987078054789120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G026082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F00.g q11EdgeS005G026082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6352231252115132041129182678026429410649934866919) (6192761055586497753251840000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (198507226658563354602886598420836536013543972693) (193523782987078054789120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((12286008973 : Int) * (1099511627776) - (92220272105) * (274877906944)) * (1099511627776) = (-43076236213) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (12286008973) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (92220272105) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-43076236213) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((49144035895 : Int) * (549755813888) - (46110136051) * (1099511627776)) * (1099511627776) = (-43076236207) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (49144035895) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (46110136051) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-43076236207) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-43076236213) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-43076236207) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-43076236213)) * (103079215104000000000000) = (-301533653491) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-43076236213) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-301533653491) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-43076236207)) * (103079215104000000000000) = (-301533653449) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-43076236207) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-301533653449) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-301533653491) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-301533653449) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((46110136051 : Int) * (1099511627776) - (127590180525) * (549755813888)) * (1099511627776) = (-35369908423) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (46110136051) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (127590180525) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-35369908423) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((92220272105 : Int) * (1099511627776) - (127590180521) * (1099511627776)) * (17179869184) = (-552654819) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (92220272105) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (127590180521) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-552654819) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-35369908423) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-552654819) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-35369908423)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-35369908423) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-552654819)) * (1) = (0) * (1) * (17179869184) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-552654819) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((127590180521 : Int) * (1099511627776) - (152861363351) * (1099511627776)) * (549755813888) = (-12635591415) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (127590180521) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (152861363351) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-12635591415) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((127590180525 : Int) * (1099511627776) - (152861363337) * (1099511627776)) * (274877906944) = (-6317795703) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (127590180525) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (152861363337) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-6317795703) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12635591415) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-6317795703) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-12635591415)) * (549755813888000000000) = (-3629031359020974533) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-12635591415) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3629031359020974533) (549755813888000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-6317795703)) * (1374389534720000000000) = (-9072578391090276953) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-6317795703) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-9072578391090276953) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3629031359020974533) (549755813888000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9072578391090276953) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((152861363337 : Int) * (549755813888) - (83326292849) * (1099511627776)) * (1099511627776) = (-13791222361) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (152861363337) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (83326292849) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-13791222361) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((152861363351 : Int) * (1099511627776) - (166652585695) * (1099511627776)) * (137438953472) = (-1723902793) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (152861363351) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (166652585695) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1723902793) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13791222361) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1723902793) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-13791222361)) * (412316860416000000000000) = (-2853943619482332002969) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-13791222361) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2853943619482332002969) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-1723902793)) * (51539607552000000000000) = (-356742951995545839497) * (375000000000) * (137438953472) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1723902793) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-356742951995545839497) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2853943619482332002969) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-356742951995545839497) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0377 : ((166652585695 : Int) * (549755813888) - (84184835481) * (1099511627776)) * (1099511627776) = (-1717085267) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (166652585695) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (84184835481) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-1717085267) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((83326292849 : Int) * (1099511627776) - (168369670959) * (549755813888)) * (1099511627776) = (-1717085261) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (83326292849) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (168369670959) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1717085261) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1717085267) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1717085261) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-1717085267)) * (8246337208320000000000) = (-8958177793216529479) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1717085267) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-8958177793216529479) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-1717085261)) * (8246337208320000000000) = (-8958177761914026457) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1717085261) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-8958177761914026457) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8958177793216529479) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-8958177761914026457) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0426 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((168369670959 : Int) * (1099511627776) - (157947440629) * (1099511627776)) * (549755813888) = (5211115165) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (168369670959) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (157947440629) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5211115165) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((84184835481 : Int) * (68719476736) - (9871715039) * (549755813888)) * (549755813888) = (5211115169) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (84184835481) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (9871715039) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (5211115169) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5211115165) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (5211115169) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (5211115165)) * (10307921510400000000000) = (83810054127428563523) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5211115165) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (83810054127428563523) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (5211115169)) * (51539607552000000000000) = (419050270958801623739) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5211115169) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (419050270958801623739) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (83810054127428563523) (10307921510400000000000)), (Li2Lean.P0.Q11Data.N3.frac (419050270958801623739) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((9871715039 : Int) * (549755813888) - (67819918375) * (68719476736)) * (549755813888) = (11153801937) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (9871715039) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (67819918375) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (11153801937) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((157947440629 : Int) * (1099511627776) - (135639836727) * (1099511627776)) * (549755813888) = (11153801951) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (157947440629) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (135639836727) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11153801951) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11153801937) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (11153801951) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (11153801937)) * (17179869184000000000000) = (348556310527532066021) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11153801937) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (348556310527532066021) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (11153801951)) * (51539607552000000000000) = (1045668932895096198049) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11153801951) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1045668932895096198049) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (348556310527532066021) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1045668932895096198049) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((135639836727 : Int) * (68719476736) - (6367162017) * (1099511627776)) * (1099511627776) = (33765244455) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (135639836727) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (6367162017) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (33765244455) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((67819918375 : Int) * (274877906944) - (25468648067) * (549755813888)) * (549755813888) = (16882622241) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (67819918375) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (25468648067) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (16882622241) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P07.g q11EdgeS005G026082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (33765244455) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (16882622241) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (33765244455)) * (6871947673600000000000) = (211032777841498983703) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (33765244455) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (211032777841498983703) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (16882622241)) * (17179869184000000000000) = (527581945025622459253) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (16882622241) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (527581945025622459253) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P07.g q11EdgeS005G026082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (211032777841498983703) (6871947673600000000000)), (Li2Lean.P0.Q11Data.N3.frac (527581945025622459253) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((131502628519 : Int) * (1099511627776) - (-166039612855) * (1099511627776)) * (549755813888) = (148771120687) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (131502628519) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-166039612855) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (148771120687) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((131502628529 : Int) * (549755813888) - (-83019806429) * (1099511627776)) * (1099511627776) = (297542241387) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (131502628529) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-83019806429) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (297542241387) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (148771120687) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (297542241387) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (148771120687)) * (103079215104000000000000) = (21707066393954335643417) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (148771120687) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (21707066393954335643417) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (297542241387)) * (68719476736000000000000) = (14471377596601830039039) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (297542241387) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14471377596601830039039) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21707066393954335643417) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14471377596601830039039) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0618 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((504023039675 : Int) * (1099511627776) - (131502628529) * (549755813888)) * (1099511627776) = (876543450821) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (504023039675) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (131502628529) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (876543450821) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((1008046079355 : Int) * (1099511627776) - (131502628519) * (1099511627776)) * (274877906944) = (219135862709) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (1008046079355) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (131502628519) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (219135862709) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F02.g q11EdgeS005G026082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (876543450821) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (219135862709) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (876543450821)) * (329853488332800000000000) = (57157529270128553734001) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (876543450821) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (57157529270128553734001) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (219135862709)) * (82463372083200000000000) = (14289382317776667936929) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (219135862709) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (14289382317776667936929) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F02.g q11EdgeS005G026082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57157529270128553734001) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (14289382317776667936929) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((2282496970093 : Int) * (1099511627776) - (1008046079355) * (1099511627776)) * (549755813888) = (637225445369) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2282496970093) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1008046079355) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (637225445369) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((2282496970099 : Int) * (549755813888) - (504023039675) * (1099511627776)) * (1099511627776) = (1274450890749) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (2282496970099) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (504023039675) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1274450890749) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F03.g q11EdgeS005G026082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (637225445369) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1274450890749) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (637225445369)) * (274877906944000000000000) = (1420489319182564004341) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (637225445369) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1420489319182564004341) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1274450890749)) * (549755813888000000000000) = (2840978638389648973161) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1274450890749) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2840978638389648973161) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F03.g q11EdgeS005G026082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1420489319182564004341) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2840978638389648973161) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0708 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((3852696072515 : Int) * (1099511627776) - (2282496970099) * (1099511627776)) * (68719476736) = (98137443901) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (3852696072515) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2282496970099) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (98137443901) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((3852696076553 : Int) * (1099511627776) - (2282496970093) * (1099511627776)) * (274877906944) = (392549776615) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (3852696076553) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2282496970093) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (392549776615) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F04.g q11EdgeS005G026082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (98137443901) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (392549776615) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (98137443901)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (98137443901) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (392549776615)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (392549776615) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F04.g q11EdgeS005G026082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (193523782987078054789120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (387047565974156109578240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((106915801093 : Int) * (193523782987078054789120000000000000000000000000) - (198507226658563354602886598420836536013543972693) * (549755813888)) * (387047565974156109578240000000000000000000000000) = (-321741942264331930343987780246631320165515679761) * (549755813888) * (193523782987078054789120000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (106915801093) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (198507226658563354602886598420836536013543972693) (193523782987078054789120000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-321741942264331930343987780246631320165515679761) (387047565974156109578240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (6192761055586497753251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (6192761055586497753251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((213831602199 : Int) * (6192761055586497753251840000000000000000000000000) - (6352231252115132041129182678026429410649934866919) * (1099511627776)) * (6192761055586497753251840000000000000000000000000) = (-5147871075197195895538394613930455442144075491919) * (1099511627776) * (6192761055586497753251840000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (213831602199) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (6352231252115132041129182678026429410649934866919) (6192761055586497753251840000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5147871075197195895538394613930455442144075491919) (6192761055586497753251840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082E0.g q11EdgeS005G026082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G026082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F00.g q11EdgeS005G026082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-321741942264331930343987780246631320165515679761) (387047565974156109578240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5147871075197195895538394613930455442144075491919) (6192761055586497753251840000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (-301533653491) * (1)) * (103079215104000000000000) = (-301533653491) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-301533653491) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-301533653491) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (-301533653449) * (1)) * (103079215104000000000000) = (-301533653449) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-301533653449) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-301533653449) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-301533653491) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-301533653449) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-301533653491 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-301533653491) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-301533653491) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-301533653491) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-301533653449 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-301533653449) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-301533653449) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-301533653449) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-301533653491) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-301533653449) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-301533653491 : Int) * (549755813888000000000) + (-3629031359020974533) * (103079215104000000000000)) * (206158430208000000000000) = (-1360886760235932756857) * (103079215104000000000000) * (549755813888000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-301533653491) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-3629031359020974533) (549755813888000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1360886760235932756857) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-301533653449 : Int) * (1374389534720000000000) + (-9072578391090276953) * (103079215104000000000000)) * (25769803776000000000000) = (-170110844908326106231) * (103079215104000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-301533653449) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-9072578391090276953) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-170110844908326106231) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1360886760235932756857) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-170110844908326106231) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-1360886760235932756857 : Int) * (412316860416000000000000) + (-2853943619482332002969) * (206158430208000000000000)) * (137438953472000000000000) = (-1858572379984732505561) * (206158430208000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-1360886760235932756857) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2853943619482332002969) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1858572379984732505561) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-170110844908326106231 : Int) * (51539607552000000000000) + (-356742951995545839497) * (25769803776000000000000)) * (51539607552000000000000) = (-696964641812198051959) * (25769803776000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-170110844908326106231) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-356742951995545839497) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-696964641812198051959) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1858572379984732505561) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-696964641812198051959) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-1858572379984732505561 : Int) * (8246337208320000000000) + (-8958177793216529479) * (137438953472000000000000)) * (412316860416000000000000) = (-6023626029615023990633) * (137438953472000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-1858572379984732505561) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-8958177793216529479) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6023626029615023990633) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-696964641812198051959 : Int) * (8246337208320000000000) + (-8958177761914026457) * (51539607552000000000000)) * (206158430208000000000000) = (-3011813011296642869261) * (51539607552000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-696964641812198051959) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-8958177761914026457) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3011813011296642869261) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6023626029615023990633) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3011813011296642869261) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-6023626029615023990633 : Int) * (10307921510400000000000) + (83810054127428563523) * (412316860416000000000000)) * (137438953472000000000000) = (-890407954839293816571) * (412316860416000000000000) * (10307921510400000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-6023626029615023990633) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (83810054127428563523) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-890407954839293816571) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-3011813011296642869261 : Int) * (51539607552000000000000) + (419050270958801623739) * (206158430208000000000000)) * (13743895347200000000000) = (-89040795164095758287) * (206158430208000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-3011813011296642869261) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (419050270958801623739) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-89040795164095758287) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-890407954839293816571) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-89040795164095758287) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-890407954839293816571 : Int) * (17179869184000000000000) + (348556310527532066021) * (137438953472000000000000)) * (137438953472000000000000) = (1898042529380962711597) * (137438953472000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-890407954839293816571) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (348556310527532066021) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1898042529380962711597) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-89040795164095758287 : Int) * (51539607552000000000000) + (1045668932895096198049) * (13743895347200000000000)) * (206158430208000000000000) = (2847063804118948417891) * (13743895347200000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-89040795164095758287) (13743895347200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1045668932895096198049) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2847063804118948417891) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1898042529380962711597) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2847063804118948417891) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((1898042529380962711597 : Int) * (6871947673600000000000) + (211032777841498983703) * (137438953472000000000000)) * (137438953472000000000000) = (6118698086210942385657) * (137438953472000000000000) * (6871947673600000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (1898042529380962711597) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (211032777841498983703) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6118698086210942385657) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((2847063804118948417891 : Int) * (17179869184000000000000) + (527581945025622459253) * (206158430208000000000000)) * (206158430208000000000000) = (9178047144426417928927) * (206158430208000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (2847063804118948417891) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (527581945025622459253) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9178047144426417928927) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P07.g q11EdgeS005G026082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6118698086210942385657) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9178047144426417928927) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (6118698086210942385657)) * (68719476736000000000000) = (6118698086210942385657) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (6118698086210942385657) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6118698086210942385657) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (9178047144426417928927)) * (103079215104000000000000) = (9178047144426417928927) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9178047144426417928927) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9178047144426417928927) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P07.g q11EdgeS005G026082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6118698086210942385657) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9178047144426417928927) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (387047565974156109578240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (297252530668151892156088320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-321741942264331930343987780246631320165515679761 : Int) * (103079215104000000000000) - (9178047144426417928927) * (387047565974156109578240000000000000000000000000)) * (297252530668151892156088320000000000000000000000000) = (-273564813154117159214519812413971787623989821353323) * (387047565974156109578240000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-321741942264331930343987780246631320165515679761) (387047565974156109578240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9178047144426417928927) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-273564813154117159214519812413971787623989821353323) (297252530668151892156088320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (6192761055586497753251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (198168353778767928104058880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-5147871075197195895538394613930455442144075491919 : Int) * (68719476736000000000000) - (6118698086210942385657) * (6192761055586497753251840000000000000000000000000)) * (198168353778767928104058880000000000000000000000000) = (-182376542040668320449544073070468515128562808319533) * (6192761055586497753251840000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-5147871075197195895538394613930455442144075491919) (6192761055586497753251840000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (6118698086210942385657) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-182376542040668320449544073070468515128562808319533) (198168353778767928104058880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082E0.g q11EdgeS005G026082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G026082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F00.g q11EdgeS005G026082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P07.g q11EdgeS005G026082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-273564813154117159214519812413971787623989821353323) (297252530668151892156088320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-182376542040668320449544073070468515128562808319533) (198168353778767928104058880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (21707066393954335643417) * (1)) * (103079215104000000000000) = (21707066393954335643417) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (21707066393954335643417) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (21707066393954335643417) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (68719476736000000000000) + (14471377596601830039039) * (1)) * (68719476736000000000000) = (14471377596601830039039) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (14471377596601830039039) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14471377596601830039039) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21707066393954335643417) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14471377596601830039039) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((21707066393954335643417 : Int) * (329853488332800000000000) + (57157529270128553734001) * (103079215104000000000000)) * (549755813888000000000000) = (211033569551304046321559) * (103079215104000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (21707066393954335643417) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (57157529270128553734001) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (211033569551304046321559) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((14471377596601830039039 : Int) * (82463372083200000000000) + (14289382317776667936929) * (68719476736000000000000)) * (412316860416000000000000) = (158275177168494319918879) * (68719476736000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (14471377596601830039039) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14289382317776667936929) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (158275177168494319918879) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F02.g q11EdgeS005G026082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (211033569551304046321559) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (158275177168494319918879) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((211033569551304046321559 : Int) * (274877906944000000000000) + (1420489319182564004341) * (549755813888000000000000)) * (549755813888000000000000) = (213874548189669174330241) * (549755813888000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (211033569551304046321559) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1420489319182564004341) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (213874548189669174330241) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((158275177168494319918879 : Int) * (549755813888000000000000) + (2840978638389648973161) * (412316860416000000000000)) * (1649267441664000000000000) = (641623644589146226594999) * (412316860416000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (158275177168494319918879) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2840978638389648973161) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (641623644589146226594999) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F02.g q11EdgeS005G026082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F03.g q11EdgeS005G026082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (213874548189669174330241) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (641623644589146226594999) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((213874548189669174330241 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (213874548189669174330241) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (213874548189669174330241) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (213874548189669174330241) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((641623644589146226594999 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (641623644589146226594999) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (641623644589146226594999) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (641623644589146226594999) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F02.g q11EdgeS005G026082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F03.g q11EdgeS005G026082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F04.g q11EdgeS005G026082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (213874548189669174330241) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (641623644589146226594999) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (297252530668151892156088320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (4756040490690430274497413120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-273564813154117159214519812413971787623989821353323 : Int) * (1649267441664000000000000) - (641623644589146226594999) * (297252530668151892156088320000000000000000000000000)) * (4756040490690430274497413120000000000000000000000000) = (-6227305776077046760531518410425717230297849592825043) * (297252530668151892156088320000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-273564813154117159214519812413971787623989821353323) (297252530668151892156088320000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (641623644589146226594999) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6227305776077046760531518410425717230297849592825043) (4756040490690430274497413120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (198168353778767928104058880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (1585346830230143424832471040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-182376542040668320449544073070468515128562808319533 : Int) * (549755813888000000000000) - (213874548189669174330241) * (198168353778767928104058880000000000000000000000000)) * (1585346830230143424832471040000000000000000000000000) = (-2075768591509712446189240913899419463617370874759389) * (198168353778767928104058880000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-182376542040668320449544073070468515128562808319533) (198168353778767928104058880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (213874548189669174330241) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2075768591509712446189240913899419463617370874759389) (1585346830230143424832471040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082E0.g q11EdgeS005G026082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G026082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F00.g q11EdgeS005G026082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P07.g q11EdgeS005G026082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F02.g q11EdgeS005G026082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F03.g q11EdgeS005G026082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F04.g q11EdgeS005G026082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6227305776077046760531518410425717230297849592825043) (4756040490690430274497413120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2075768591509712446189240913899419463617370874759389) (1585346830230143424832471040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (549755813888) - (-159159351245) * (51539607552000000000000)) * (51539607552000000000000) = (19383202749644208314171) * (51539607552000000000000) * (549755813888) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-159159351245) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19383202749644208314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (549755813888) - (-159159351283) * (103079215104000000000000)) * (103079215104000000000000) = (38766405506497969454039) * (103079215104000000000000) * (549755813888) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-159159351283) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (38766405506497969454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G026082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19383202749644208314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (38766405506497969454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (19383202749644208314171)) * (25769803776000000000000) = (19383202749644208314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (19383202749644208314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19383202749644208314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (38766405506497969454039)) * (51539607552000000000000) = (38766405506497969454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (38766405506497969454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (38766405506497969454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G026082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19383202749644208314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (38766405506497969454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (4756040490690430274497413120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (1585346830230143424832471040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-6227305776077046760531518410425717230297849592825043 : Int) * (51539607552000000000000) - (38766405506497969454039) * (4756040490690430274497413120000000000000000000000000)) * (1585346830230143424832471040000000000000000000000000) = (-3268214576934196397547490328135657303592499343441681) * (4756040490690430274497413120000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-6227305776077046760531518410425717230297849592825043) (4756040490690430274497413120000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (38766405506497969454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3268214576934196397547490328135657303592499343441681) (1585346830230143424832471040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (1585346830230143424832471040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (4756040490690430274497413120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-2075768591509712446189240913899419463617370874759389 : Int) * (25769803776000000000000) - (19383202749644208314171) * (1585346830230143424832471040000000000000000000000000)) * (4756040490690430274497413120000000000000000000000000) = (-9804643728589387061102039189570199926909221999278167) * (1585346830230143424832471040000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-2075768591509712446189240913899419463617370874759389) (1585346830230143424832471040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (19383202749644208314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9804643728589387061102039189570199926909221999278167) (4756040490690430274497413120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082E0.g q11EdgeS005G026082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G026082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F00.g q11EdgeS005G026082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P07.g q11EdgeS005G026082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F02.g q11EdgeS005G026082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F03.g q11EdgeS005G026082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F04.g q11EdgeS005G026082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G026082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3268214576934196397547490328135657303592499343441681) (1585346830230143424832471040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9804643728589387061102039189570199926909221999278167) (4756040490690430274497413120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G026082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3268214576934196397547490328135657303592499343441681) (1585346830230143424832471040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9804643728589387061102039189570199926909221999278167) (4756040490690430274497413120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G026082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082E0.g q11EdgeS005G026082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G026082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F00.g q11EdgeS005G026082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P07.g q11EdgeS005G026082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F02.g q11EdgeS005G026082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F03.g q11EdgeS005G026082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F04.g q11EdgeS005G026082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G026082FS48.v))) q11EdgeS005G026082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082E0.g q11EdgeS005G026082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G026082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F00.g q11EdgeS005G026082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P00.g q11EdgeS005G026082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P01.g q11EdgeS005G026082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P02.g q11EdgeS005G026082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P03.g q11EdgeS005G026082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P04.g q11EdgeS005G026082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P05.g q11EdgeS005G026082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P06.g q11EdgeS005G026082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082P07.g q11EdgeS005G026082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F01.g q11EdgeS005G026082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F02.g q11EdgeS005G026082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F03.g q11EdgeS005G026082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G026082F04.g q11EdgeS005G026082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G026082FS48.v))) = q11EdgeS005G026082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G026082DCore_exact : q11DIcore q11EdgeS005G026082Xp q11EdgeS005G026082Yp q11EdgeS005G026082PE q11EdgeS005G026082FE q11EdgeS005G026082E0 q11EdgeS005G026082E2 q11LiteralS005G026082FS48 = q11EdgeS005G026082D := by
  refine q11DICore082_exact q11EdgeS005G026082Xp q11EdgeS005G026082Yp q11EdgeS005G026082PE q11EdgeS005G026082FE q11EdgeS005G026082E0 q11EdgeS005G026082E2 q11LiteralS005G026082FS48 q11EdgeGlobals082L11 q11EdgeS005G026082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G026082Xp = N3.frac (-1857872119782300000) (2362350866541480161) := by simp only [q11EdgeS005G026082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G026082Yp = N3.frac (-426478348437998956869) (472470173308296032200) := by simp only [q11EdgeS005G026082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G026082FS48.c0 = N3.frac (769390131754438788323416905277952927150698184977345421217360598057707827188794006742210185488270616930554078475765989113103518825443582745370350431542339589063769415604326563724783338745871103578407445475829303006841434300447267616369906595057067628071483523505434866149413727568765354623590269876193924003215717943464531088365385246373360153228335922851840076473339322375561523006841410167562175502665785154168383039474793873989824009318398196178885633728136785238998675304640726628402280235715564831215754829594322678162474664506966323283552188364014923865310058568140847684407395018952724656121762664965655140772899219720526671071350995902263509249617258380719087695061716005998199952506796469232217081896556198404534516772889907716580908447470497493902782530661759277394810864281531196705893738603145317333615290893718901605310330715826751024389357234043496691271080732000340481) (832781876420820670629083904305939237472224686270107436371544940274874874425396933178711124451865140025160168472001290960528267821956963114860303234358466872389286304555514446274916999201268484453684254565744586804534603307908567601313098534401140176371881020554402131109602447932420517843793015169152788519152206316510032955904971077944175745267770640746342116976895215291671915269970644197461277894155336581488639254358515927892565783614141032322265121227453669516415819463039446749153338744970824700527249074052180697384462062081317752429597140956378697040936971925987800441827137850316445750694113732188976620060489699270259528345084639174505647272108223784700409628845740371535399914944820810321939247758091857803075610888304766911488005159731922450038724541945421085654527001433890355851289463286603342117096993564622416866924082325804482015593069076159348083271080732000340481) := by simp only [q11LiteralS005G026082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G026082FS48.c1 = N3.frac (-969689949960510383453902110398203822272130003141222363663170242907496952873449688272550055992339448893141866671356677282372929436612700525556776905736194843925689451988594620320563802411862171918805525101209731254360651122842400084888616641784127678379762474571157498674214160127717849198268073671317853391257580479357242912686474389438509072334788643620957577003032944972612008761740701375256428844202884352793590373476787051407187783148262199734275468492023239709668368321685783426028749214009442953419852726404672045323023947090177616781032180892864932850901741164898538527081475275105184688566904505335833219935503587845041366661882195705623591927038524453990137407811452256831838261557732268121319109048885357528953069028890116351662772950480035980646364261787432323953953235457778770043043477073310024923077781651902682891945617239461083084718552109787573585421343975372837008492748761706697441) (1967322987402765556213545206608161010371978210119444068375071351550030347719252328747191071479212130294335358549649418528728308328194656734404670537214943658270385364463176500098875642948005819536808266030158125777928856799202141851019004817924264692855899288241070205421656859000844161956894061231359641149002366338567634710839717842765106711475069206616383621035044203497267646082157945754012587720039564257194139122849092379852765490239165588767113248271836480883908842914400522085816807726055657353339077605829138813159543613722777551147416341647161684228808723931471743428521875990272863730552802622372735559511648756110766956930463956117271434933993625083819182061622080489701155479269411946622562799229990984496914995061464283464254452542005173111154294740286701847637889901330742195009612011554486122086851922986085954376578822827930679908771577611987795452353762741781584448992748761706697441) := by simp only [q11LiteralS005G026082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G026082FS48.s0 = N3.frac (-318691824265810674311682402406951440306549413255276840994831335734981056163521346735262616077427328559935625902480129726207447398998921625854636887099293808727050705424062532894295423610344953732471944819187877230601125100694611764971720349840888478128023498121121936211211383042310621304961223526585697849351399605450989593620065722673741098634958278650148407035230766154003378067928818152862470702461992936055647684419415684693818572600585324856632373944856063044343044574194604034247421280202608350657205474743647085403304271114562136013779133830922673587687430917710764537827034540204894489416541867177966571565757647624250948230006251254940945064979420463251571080309323031065615562416286036034750079579653213451853313617289021163998251427641837480719638621753192571497482002328677409631475094611437895411535669818007541140877249210835967293064282491837773932932780848000000000) (832781876420820670629083904305939237472224686270107436371544940274874874425396933178711124451865140025160168472001290960528267821956963114860303234358466872389286304555514446274916999201268484453684254565744586804534603307908567601313098534401140176371881020554402131109602447932420517843793015169152788519152206316510032955904971077944175745267770640746342116976895215291671915269970644197461277894155336581488639254358515927892565783614141032322265121227453669516415819463039446749153338744970824700527249074052180697384462062081317752429597140956378697040936971925987800441827137850316445750694113732188976620060489699270259528345084639174505647272108223784700409628845740371535399914944820810321939247758091857803075610888304766911488005159731922450038724541945421085654527001433890355851289463286603342117096993564622416866924082325804482015593069076159348083271080732000340481) := by simp only [q11LiteralS005G026082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G026082FS48.s1 = N3.frac (1711742135284670998908760602487382961284968814889823951015649524418406371495522665699870472740711157774894553180363361605613651579571968589241181343277978805724073597073098916918822470006894183184962852139281182747123889592026352637867992757256274794304617150285623152439700375610300374292442142666305882348615273611623168354003688640262548045597697246428576870719194689410087094356616761097641791082028462788719836505519475716121439641589755668899829540431092618078042289859100282335359855816003703372527157411736337052231685964840353755038231407636224089263872211960354216215365712691838920413546774748614096198077690249495459342465764160658649261910626100256466606348220175485609167319939380960512339971287933109914869327060697984814963281130235076471974104335979974093263161676222921577249105612419643671343744870902071081596838443601812750824313473982906567017979832924212623488414272289000000000) (1967322987402765556213545206608161010371978210119444068375071351550030347719252328747191071479212130294335358549649418528728308328194656734404670537214943658270385364463176500098875642948005819536808266030158125777928856799202141851019004817924264692855899288241070205421656859000844161956894061231359641149002366338567634710839717842765106711475069206616383621035044203497267646082157945754012587720039564257194139122849092379852765490239165588767113248271836480883908842914400522085816807726055657353339077605829138813159543613722777551147416341647161684228808723931471743428521875990272863730552802622372735559511648756110766956930463956117271434933993625083819182061622080489701155479269411946622562799229990984496914995061464283464254452542005173111154294740286701847637889901330742195009612011554486122086851922986085954376578822827930679908771577611987795452353762741781584448992748761706697441) := by simp only [q11LiteralS005G026082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G026082FS48.v.lo = N3.frac (-159159351283) (549755813888) := by simp only [q11LiteralS005G026082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G026082FS48.v.hi = N3.frac (-159159351245) (549755813888) := by simp only [q11LiteralS005G026082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G026082FS48.d.lo = N3.frac (25902687503) (274877906944) := by simp only [q11LiteralS005G026082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G026082FS48.d.hi = N3.frac (51805375423) (549755813888) := by simp only [q11LiteralS005G026082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G026082P00.g.lo = N3.frac (12286008973) (274877906944) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G026082P00.g.hi = N3.frac (49144035895) (1099511627776) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G026082P00.l.lo = N3.frac (-733808546439) (2199023255552) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G026082P00.l.hi = N3.frac (-733808546437) (2199023255552) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G026082P00.a.lo = N3.frac (-100055956673) (549755813888) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G026082P00.a.hi = N3.frac (-1563374323) (8589934592) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G026082PE.getD 0 dflt).g.lo = q11EdgeS005G026082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G026082PE.getD 0 dflt).g.lo = N3.frac (12286008973) (274877906944) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G026082PE.getD 0 dflt).g.hi = q11EdgeS005G026082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G026082PE.getD 0 dflt).g.hi = N3.frac (49144035895) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G026082PE.getD 0 dflt).l.lo = q11EdgeS005G026082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G026082PE.getD 0 dflt).l.lo = N3.frac (-733808546439) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G026082PE.getD 0 dflt).l.hi = q11EdgeS005G026082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G026082PE.getD 0 dflt).l.hi = N3.frac (-733808546437) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G026082PE.getD 0 dflt).a.lo = q11EdgeS005G026082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G026082PE.getD 0 dflt).a.lo = N3.frac (-100055956673) (549755813888) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G026082PE.getD 0 dflt).a.hi = q11EdgeS005G026082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G026082PE.getD 0 dflt).a.hi = N3.frac (-1563374323) (8589934592) := hBridge33.trans hBridge22
  have hInt35 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-1857872119782300000 : Int) * 1 < (0 : Int) * 2362350866541480161 := by decide +kernel
  have hBridge38 : q11EdgeS005G026082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-1857872119782300000 : Int) * (-733808546437 : Int) * (162339515415566686702845034496 : Int) = (42603826240102422371270784375 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) = N3.frac (42603826240102422371270784375) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-1857872119782300000 : Int) * (-733808546439 : Int) * (162339515415566686702845034496 : Int) = (42603826240218539378757178125 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) = N3.frac (42603826240218539378757178125) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (472470173308296032200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-426478348437998956869 : Int) * 1 < (0 : Int) * 472470173308296032200 := by decide +kernel
  have hBridge52 : q11EdgeS005G026082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4058487885389167167571125862400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-426478348437998956869 : Int) * (-1563374323 : Int) * (4058487885389167167571125862400 : Int) = (666745299263414726669779074687 : Int) * 472470173308296032200 * 8589934592 := by decide +kernel
  have hBridge57 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi) = N3.frac (666745299263414726669779074687) (4058487885389167167571125862400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-426478348437998956869 : Int) * (-100055956673 : Int) * (259743224664906698724552055193600 : Int) = (42671699153285020855303859736837 : Int) * 472470173308296032200 * 549755813888 := by decide +kernel
  have hBridge62 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo) = N3.frac (42671699153285020855303859736837) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (4058487885389167167571125862400 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2029243942694583583785562931200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((42603826240102422371270784375 : Int) * 4058487885389167167571125862400 + (666745299263414726669779074687 : Int) * 162339515415566686702845034496) * (2029243942694583583785562931200 : Int) = (865920477632987642975774342031 : Int) * 162339515415566686702845034496 * 4058487885389167167571125862400 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) = N3.frac (865920477632987642975774342031) (2029243942694583583785562931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((42603826240218539378757178125 : Int) * 259743224664906698724552055193600 + (42671699153285020855303859736837 : Int) * 162339515415566686702845034496) * (259743224664906698724552055193600 : Int) = (110837821137634683861315344736837 : Int) * 162339515415566686702845034496 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) = N3.frac (110837821137634683861315344736837) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G026082P01.g.lo = N3.frac (46110136051) (549755813888) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G026082P01.g.hi = N3.frac (92220272105) (1099511627776) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G026082P01.l.lo = N3.frac (-158850107675) (549755813888) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G026082P01.l.hi = N3.frac (-317700215349) (1099511627776) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G026082P01.a.lo = N3.frac (-381385321651) (1099511627776) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G026082P01.a.hi = N3.frac (-381385321649) (1099511627776) := by simp only [q11EdgeS005G026082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G026082PE.getD 1 dflt).g.lo = q11EdgeS005G026082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G026082PE.getD 1 dflt).g.lo = N3.frac (46110136051) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G026082PE.getD 1 dflt).g.hi = q11EdgeS005G026082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G026082PE.getD 1 dflt).g.hi = N3.frac (92220272105) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G026082PE.getD 1 dflt).l.lo = q11EdgeS005G026082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G026082PE.getD 1 dflt).l.lo = N3.frac (-158850107675) (549755813888) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G026082PE.getD 1 dflt).l.hi = q11EdgeS005G026082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G026082PE.getD 1 dflt).l.hi = N3.frac (-317700215349) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G026082PE.getD 1 dflt).a.lo = q11EdgeS005G026082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G026082PE.getD 1 dflt).a.lo = N3.frac (-381385321651) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G026082PE.getD 1 dflt).a.hi = q11EdgeS005G026082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G026082PE.getD 1 dflt).a.hi = N3.frac (-381385321649) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1857872119782300000 : Int) * (-317700215349 : Int) * (81169757707783343351422517248 : Int) = (18445199142054369781203834375 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) = N3.frac (18445199142054369781203834375) (81169757707783343351422517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1857872119782300000 : Int) * (-158850107675 : Int) * (40584878853891671675711258624 : Int) = (9222599571056214142473515625 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge100 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) = N3.frac (9222599571056214142473515625) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-426478348437998956869 : Int) * (-381385321649 : Int) * (519486449329813397449104110387200 : Int) = (162652582095360528899410042956981 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi) = N3.frac (162652582095360528899410042956981) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-426478348437998956869 : Int) * (-381385321651 : Int) * (519486449329813397449104110387200 : Int) = (162652582096213485596286040870719 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo) = N3.frac (162652582096213485596286040870719) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((18445199142054369781203834375 : Int) * 519486449329813397449104110387200 + (162652582095360528899410042956981 : Int) * 81169757707783343351422517248) * (519486449329813397449104110387200 : Int) = (280701856604508495499114582956981 : Int) * 81169757707783343351422517248 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) = N3.frac (280701856604508495499114582956981) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((9222599571056214142473515625 : Int) * 519486449329813397449104110387200 + (162652582096213485596286040870719 : Int) * 40584878853891671675711258624) * (519486449329813397449104110387200 : Int) = (280701856605733026619947040870719 : Int) * 40584878853891671675711258624 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) = N3.frac (280701856605733026619947040870719) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G026082P02.g.lo = N3.frac (127590180521) (1099511627776) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G026082P02.g.hi = N3.frac (127590180525) (1099511627776) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G026082P02.l.lo = N3.frac (-490071069607) (2199023255552) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G026082P02.l.hi = N3.frac (-490071069599) (2199023255552) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G026082P02.a.lo = N3.frac (-271746327269) (549755813888) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G026082P02.a.hi = N3.frac (-67936581817) (137438953472) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G026082PE.getD 2 dflt).g.lo = q11EdgeS005G026082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G026082PE.getD 2 dflt).g.lo = N3.frac (127590180521) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G026082PE.getD 2 dflt).g.hi = q11EdgeS005G026082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G026082PE.getD 2 dflt).g.hi = N3.frac (127590180525) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G026082PE.getD 2 dflt).l.lo = q11EdgeS005G026082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G026082PE.getD 2 dflt).l.lo = N3.frac (-490071069607) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G026082PE.getD 2 dflt).l.hi = q11EdgeS005G026082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G026082PE.getD 2 dflt).l.hi = N3.frac (-490071069599) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G026082PE.getD 2 dflt).a.lo = q11EdgeS005G026082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G026082PE.getD 2 dflt).a.lo = N3.frac (-271746327269) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G026082PE.getD 2 dflt).a.hi = q11EdgeS005G026082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G026082PE.getD 2 dflt).a.hi = N3.frac (-67936581817) (137438953472) := hBridge137.trans hBridge126
  have hInt139 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-1857872119782300000 : Int) * (-490071069599 : Int) * (162339515415566686702845034496 : Int) = (28452793028746037750884303125 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) = N3.frac (28452793028746037750884303125) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-1857872119782300000 : Int) * (-490071069607 : Int) * (162339515415566686702845034496 : Int) = (28452793029210505780829878125 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) = N3.frac (28452793029210505780829878125) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-426478348437998956869 : Int) * (-67936581817 : Int) * (64935806166226674681138013798400 : Int) = (28973481211837150285091472650973 : Int) * 472470173308296032200 * 137438953472 := by decide +kernel
  have hBridge153 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi) = N3.frac (28973481211837150285091472650973) (64935806166226674681138013798400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-426478348437998956869 : Int) * (-271746327269 : Int) * (259743224664906698724552055193600 : Int) = (115893924847775079488803889560761 : Int) * 472470173308296032200 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo) = N3.frac (115893924847775079488803889560761) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((28452793028746037750884303125 : Int) * 64935806166226674681138013798400 + (28973481211837150285091472650973 : Int) * 162339515415566686702845034496) * (64935806166226674681138013798400 : Int) = (40354598423335565385445193900973 : Int) * 162339515415566686702845034496 * 64935806166226674681138013798400 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) = N3.frac (40354598423335565385445193900973) (64935806166226674681138013798400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((28452793029210505780829878125 : Int) * 259743224664906698724552055193600 + (115893924847775079488803889560761 : Int) * 162339515415566686702845034496) * (259743224664906698724552055193600 : Int) = (161418393694511888738131694560761 : Int) * 162339515415566686702845034496 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) = N3.frac (161418393694511888738131694560761) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G026082P03.g.lo = N3.frac (152861363337) (1099511627776) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G026082P03.g.hi = N3.frac (152861363351) (1099511627776) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G026082P03.l.lo = N3.frac (-314990058429) (2199023255552) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G026082P03.l.hi = N3.frac (-157495029191) (1099511627776) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G026082P03.a.lo = N3.frac (-341745521165) (549755813888) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G026082P03.a.hi = N3.frac (-85436380291) (137438953472) := by simp only [q11EdgeS005G026082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G026082PE.getD 3 dflt).g.lo = q11EdgeS005G026082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G026082PE.getD 3 dflt).g.lo = N3.frac (152861363337) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G026082PE.getD 3 dflt).g.hi = q11EdgeS005G026082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G026082PE.getD 3 dflt).g.hi = N3.frac (152861363351) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G026082PE.getD 3 dflt).l.lo = q11EdgeS005G026082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G026082PE.getD 3 dflt).l.lo = N3.frac (-314990058429) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G026082PE.getD 3 dflt).l.hi = q11EdgeS005G026082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G026082PE.getD 3 dflt).l.hi = N3.frac (-157495029191) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G026082PE.getD 3 dflt).a.lo = q11EdgeS005G026082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G026082PE.getD 3 dflt).a.lo = N3.frac (-341745521165) (549755813888) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G026082PE.getD 3 dflt).a.hi = q11EdgeS005G026082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G026082PE.getD 3 dflt).a.hi = N3.frac (-85436380291) (137438953472) := hBridge185.trans hBridge174
  have hInt187 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-1857872119782300000 : Int) * (-157495029191 : Int) * (81169757707783343351422517248 : Int) = (9143925741820574595784978125 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge191 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) = N3.frac (9143925741820574595784978125) (81169757707783343351422517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-1857872119782300000 : Int) * (-314990058429 : Int) * (162339515415566686702845034496 : Int) = (18287851486369898867500209375 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) = N3.frac (18287851486369898867500209375) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-426478348437998956869 : Int) * (-85436380291 : Int) * (64935806166226674681138013798400 : Int) = (36436766363026484714121190668879 : Int) * 472470173308296032200 * 137438953472 := by decide +kernel
  have hBridge201 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi) = N3.frac (36436766363026484714121190668879) (64935806166226674681138013798400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-426478348437998956869 : Int) * (-341745521165 : Int) * (51948644932981339744910411038720 : Int) = (29149413090506483440984552326477 : Int) * 472470173308296032200 * 549755813888 := by decide +kernel
  have hBridge206 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo) = N3.frac (29149413090506483440984552326477) (51948644932981339744910411038720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((9143925741820574595784978125 : Int) * 64935806166226674681138013798400 + (36436766363026484714121190668879 : Int) * 81169757707783343351422517248) * (64935806166226674681138013798400 : Int) = (43751906956482944390749173168879 : Int) * 81169757707783343351422517248 * 64935806166226674681138013798400 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) = N3.frac (43751906956482944390749173168879) (64935806166226674681138013798400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((18287851486369898867500209375 : Int) * 51948644932981339744910411038720 + (29149413090506483440984552326477 : Int) * 162339515415566686702845034496) * (51948644932981339744910411038720 : Int) = (35001525566144851078584619326477 : Int) * 162339515415566686702845034496 * 51948644932981339744910411038720 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) = N3.frac (35001525566144851078584619326477) (51948644932981339744910411038720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G026082P04.g.lo = N3.frac (166652585695) (1099511627776) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G026082P04.g.hi = N3.frac (83326292849) (549755813888) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G026082P04.l.lo = N3.frac (-124816289011) (2199023255552) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G026082P04.l.hi = N3.frac (-124816289009) (2199023255552) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G026082P04.a.lo = N3.frac (-400986745025) (549755813888) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G026082P04.a.hi = N3.frac (-6265417891) (8589934592) := by simp only [q11EdgeS005G026082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G026082PE.getD 4 dflt).g.lo = q11EdgeS005G026082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G026082PE.getD 4 dflt).g.lo = N3.frac (166652585695) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G026082PE.getD 4 dflt).g.hi = q11EdgeS005G026082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G026082PE.getD 4 dflt).g.hi = N3.frac (83326292849) (549755813888) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G026082PE.getD 4 dflt).l.lo = q11EdgeS005G026082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G026082PE.getD 4 dflt).l.lo = N3.frac (-124816289011) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G026082PE.getD 4 dflt).l.hi = q11EdgeS005G026082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G026082PE.getD 4 dflt).l.hi = N3.frac (-124816289009) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G026082PE.getD 4 dflt).a.lo = q11EdgeS005G026082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G026082PE.getD 4 dflt).a.lo = N3.frac (-400986745025) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G026082PE.getD 4 dflt).a.hi = q11EdgeS005G026082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G026082PE.getD 4 dflt).a.hi = N3.frac (-6265417891) (8589934592) := hBridge233.trans hBridge222
  have hInt235 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-1857872119782300000 : Int) * (-124816289009 : Int) * (162339515415566686702845034496 : Int) = (7246646982640969467585646875 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) = N3.frac (7246646982640969467585646875) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-1857872119782300000 : Int) * (-124816289011 : Int) * (162339515415566686702845034496 : Int) = (7246646982757086475072040625 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) = N3.frac (7246646982757086475072040625) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (4058487885389167167571125862400 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-426478348437998956869 : Int) * (-6265417891 : Int) * (4058487885389167167571125862400 : Int) = (2672065074427570568606369943279 : Int) * 472470173308296032200 * 8589934592 := by decide +kernel
  have hBridge249 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi) = N3.frac (2672065074427570568606369943279) (4058487885389167167571125862400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-426478348437998956869 : Int) * (-400986745025 : Int) * (10389728986596267948982082207744 : Int) = (6840486590551639789569827013069 : Int) * 472470173308296032200 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo) = N3.frac (6840486590551639789569827013069) (10389728986596267948982082207744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (4058487885389167167571125862400 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (2029243942694583583785562931200 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((7246646982640969467585646875 : Int) * 4058487885389167167571125862400 + (2672065074427570568606369943279 : Int) * 162339515415566686702845034496) * (2029243942694583583785562931200 : Int) = (1426615624496797402648005557577 : Int) * 162339515415566686702845034496 * 4058487885389167167571125862400 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) = N3.frac (1426615624496797402648005557577) (2029243942694583583785562931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((7246646982757086475072040625 : Int) * 10389728986596267948982082207744 + (6840486590551639789569827013069 : Int) * 162339515415566686702845034496) * (10389728986596267948982082207744 : Int) = (7304271997448093323974437613069 : Int) * 162339515415566686702845034496 * 10389728986596267948982082207744 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) = N3.frac (7304271997448093323974437613069) (10389728986596267948982082207744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G026082P05.g.lo = N3.frac (168369670959) (1099511627776) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G026082P05.g.hi = N3.frac (84184835481) (549755813888) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G026082P05.l.lo = N3.frac (8748381491) (274877906944) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G026082P05.l.hi = N3.frac (34993525965) (1099511627776) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G026082P05.a.lo = N3.frac (-901370681041) (1099511627776) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G026082P05.a.hi = N3.frac (-901370681039) (1099511627776) := by simp only [q11EdgeS005G026082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G026082PE.getD 5 dflt).g.lo = q11EdgeS005G026082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G026082PE.getD 5 dflt).g.lo = N3.frac (168369670959) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G026082PE.getD 5 dflt).g.hi = q11EdgeS005G026082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G026082PE.getD 5 dflt).g.hi = N3.frac (84184835481) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G026082PE.getD 5 dflt).l.lo = q11EdgeS005G026082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G026082PE.getD 5 dflt).l.lo = N3.frac (8748381491) (274877906944) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G026082PE.getD 5 dflt).l.hi = q11EdgeS005G026082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G026082PE.getD 5 dflt).l.hi = N3.frac (34993525965) (1099511627776) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G026082PE.getD 5 dflt).a.lo = q11EdgeS005G026082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G026082PE.getD 5 dflt).a.lo = N3.frac (-901370681041) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G026082PE.getD 5 dflt).a.hi = q11EdgeS005G026082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G026082PE.getD 5 dflt).a.hi = N3.frac (-901370681039) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-1857872119782300000 : Int) * (34993525965 : Int) * (81169757707783343351422517248 : Int) = (-2031671758226609537419359375 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge287 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) = N3.frac (-2031671758226609537419359375) (81169757707783343351422517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-1857872119782300000 : Int) * (8748381491 : Int) * (20292439426945835837855629312 : Int) = (-507917939542137758419040625 : Int) * 2362350866541480161 * 274877906944 := by decide +kernel
  have hBridge292 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) = N3.frac (-507917939542137758419040625) (20292439426945835837855629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-426478348437998956869 : Int) * (-901370681039 : Int) * (519486449329813397449104110387200 : Int) = (384415079379947061619382117106891 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi) = N3.frac (384415079379947061619382117106891) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-426478348437998956869 : Int) * (-901370681041 : Int) * (519486449329813397449104110387200 : Int) = (384415079380800018316258115020629 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo) = N3.frac (384415079380800018316258115020629) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-2031671758226609537419359375 : Int) * 519486449329813397449104110387200 + (384415079379947061619382117106891 : Int) * 81169757707783343351422517248) * (519486449329813397449104110387200 : Int) = (371412380127296760579898217106891 : Int) * 81169757707783343351422517248 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) = N3.frac (371412380127296760579898217106891) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-507917939542137758419040625 : Int) * 519486449329813397449104110387200 + (384415079380800018316258115020629 : Int) * 20292439426945835837855629312) * (519486449329813397449104110387200 : Int) = (371412380128521291700730675020629 : Int) * 20292439426945835837855629312 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) = N3.frac (371412380128521291700730675020629) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G026082P06.g.lo = N3.frac (9871715039) (68719476736) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G026082P06.g.hi = N3.frac (157947440629) (1099511627776) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G026082P06.l.lo = N3.frac (16425559043) (137438953472) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G026082P06.l.hi = N3.frac (131404472347) (1099511627776) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G026082P06.a.lo = N3.frac (-984670524467) (1099511627776) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G026082P06.a.hi = N3.frac (-984670524465) (1099511627776) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G026082PE.getD 6 dflt).g.lo = q11EdgeS005G026082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G026082PE.getD 6 dflt).g.lo = N3.frac (9871715039) (68719476736) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G026082PE.getD 6 dflt).g.hi = q11EdgeS005G026082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G026082PE.getD 6 dflt).g.hi = N3.frac (157947440629) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G026082PE.getD 6 dflt).l.lo = q11EdgeS005G026082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G026082PE.getD 6 dflt).l.lo = N3.frac (16425559043) (137438953472) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G026082PE.getD 6 dflt).l.hi = q11EdgeS005G026082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G026082PE.getD 6 dflt).l.hi = N3.frac (131404472347) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G026082PE.getD 6 dflt).a.lo = q11EdgeS005G026082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G026082PE.getD 6 dflt).a.lo = N3.frac (-984670524467) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G026082PE.getD 6 dflt).a.hi = q11EdgeS005G026082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G026082PE.getD 6 dflt).a.hi = N3.frac (-984670524465) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-1857872119782300000 : Int) * (131404472347 : Int) * (81169757707783343351422517248 : Int) = (-7629147049631109750314315625 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge335 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) = N3.frac (-7629147049631109750314315625) (81169757707783343351422517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (10146219713472917918927814656 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-1857872119782300000 : Int) * (16425559043 : Int) * (10146219713472917918927814656 : Int) = (-953643381182116779885590625 : Int) * 2362350866541480161 * 137438953472 := by decide +kernel
  have hBridge340 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) = N3.frac (-953643381182116779885590625) (10146219713472917918927814656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (103897289865962679489820822077440 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-426478348437998956869 : Int) * (-984670524465 : Int) * (103897289865962679489820822077440 : Int) = (83988131805882289279064228860017 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi) = N3.frac (83988131805882289279064228860017) (103897289865962679489820822077440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-426478348437998956869 : Int) * (-984670524467 : Int) * (519486449329813397449104110387200 : Int) = (419940659030264403092197142213823 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo) = N3.frac (419940659030264403092197142213823) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (103897289865962679489820822077440 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (103897289865962679489820822077440 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-7629147049631109750314315625 : Int) * 103897289865962679489820822077440 + (83988131805882289279064228860017 : Int) * 81169757707783343351422517248) * (103897289865962679489820822077440 : Int) = (74222823582354468798661904860017 : Int) * 81169757707783343351422517248 * 103897289865962679489820822077440 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) = N3.frac (74222823582354468798661904860017) (103897289865962679489820822077440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (10146219713472917918927814656 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-953643381182116779885590625 : Int) * 519486449329813397449104110387200 + (419940659030264403092197142213823 : Int) * 10146219713472917918927814656) * (519486449329813397449104110387200 : Int) = (371114117913740023962054902213823 : Int) * 10146219713472917918927814656 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) = N3.frac (371114117913740023962054902213823) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G026082P07.g.lo = N3.frac (135639836727) (1099511627776) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G026082P07.g.hi = N3.frac (67819918375) (549755813888) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G026082P07.l.lo = N3.frac (224934949121) (1099511627776) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G026082P07.l.hi = N3.frac (449869898283) (2199023255552) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G026082P07.a.lo = N3.frac (-1054735008639) (1099511627776) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G026082P07.a.hi = N3.frac (-1054735008637) (1099511627776) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G026082PE.getD 7 dflt).g.lo = q11EdgeS005G026082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G026082PE.getD 7 dflt).g.lo = N3.frac (135639836727) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G026082PE.getD 7 dflt).g.hi = q11EdgeS005G026082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G026082PE.getD 7 dflt).g.hi = N3.frac (67819918375) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G026082PE.getD 7 dflt).l.lo = q11EdgeS005G026082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G026082PE.getD 7 dflt).l.lo = N3.frac (224934949121) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G026082PE.getD 7 dflt).l.hi = q11EdgeS005G026082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G026082PE.getD 7 dflt).l.hi = N3.frac (449869898283) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G026082PE.getD 7 dflt).a.lo = q11EdgeS005G026082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G026082PE.getD 7 dflt).a.lo = N3.frac (-1054735008639) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G026082PE.getD 7 dflt).a.hi = q11EdgeS005G026082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G026082PE.getD 7 dflt).a.hi = N3.frac (-1054735008637) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-1857872119782300000 : Int) * (449869898283 : Int) * (162339515415566686702845034496 : Int) = (-26118773173415152909493465625 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) = N3.frac (-26118773173415152909493465625) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-1857872119782300000 : Int) * (224934949121 : Int) * (81169757707783343351422517248 : Int) = (-13059386585517377128011196875 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) = N3.frac (-13059386585517377128011196875) (81169757707783343351422517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-426478348437998956869 : Int) * (-1054735008637 : Int) * (519486449329813397449104110387200 : Int) = (449821644523246325232221705477553 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi) = N3.frac (449821644523246325232221705477553) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-426478348437998956869 : Int) * (-1054735008639 : Int) * (519486449329813397449104110387200 : Int) = (449821644524099281929097703391291 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo) = N3.frac (449821644524099281929097703391291) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-26118773173415152909493465625 : Int) * 519486449329813397449104110387200 + (449821644523246325232221705477553 : Int) * 162339515415566686702845034496) * (519486449329813397449104110387200 : Int) = (366241570368317835921842615477553 : Int) * 162339515415566686702845034496 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)) = N3.frac (366241570368317835921842615477553) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-13059386585517377128011196875 : Int) * 519486449329813397449104110387200 + (449821644524099281929097703391291 : Int) * 81169757707783343351422517248) * (519486449329813397449104110387200 : Int) = (366241570376788068309826043391291 : Int) * 81169757707783343351422517248 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)) = N3.frac (366241570376788068309826043391291) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G026082P08.g.lo = N3.frac (25468648067) (274877906944) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G026082P08.g.hi = N3.frac (6367162017) (68719476736) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G026082P08.l.lo = N3.frac (157311238783) (549755813888) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G026082P08.l.hi = N3.frac (314622477567) (1099511627776) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G026082P08.a.lo = N3.frac (-1114033755269) (1099511627776) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G026082P08.a.hi = N3.frac (-1114033755267) (1099511627776) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G026082PE.getD 8 dflt).g.lo = q11EdgeS005G026082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G026082PE.getD 8 dflt).g.lo = N3.frac (25468648067) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G026082PE.getD 8 dflt).g.hi = q11EdgeS005G026082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G026082PE.getD 8 dflt).g.hi = N3.frac (6367162017) (68719476736) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G026082PE.getD 8 dflt).l.lo = q11EdgeS005G026082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G026082PE.getD 8 dflt).l.lo = N3.frac (157311238783) (549755813888) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G026082PE.getD 8 dflt).l.hi = q11EdgeS005G026082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G026082PE.getD 8 dflt).l.hi = N3.frac (314622477567) (1099511627776) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G026082PE.getD 8 dflt).a.lo = q11EdgeS005G026082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G026082PE.getD 8 dflt).a.lo = N3.frac (-1114033755269) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G026082PE.getD 8 dflt).a.hi = q11EdgeS005G026082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G026082PE.getD 8 dflt).a.hi = N3.frac (-1114033755267) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-1857872119782300000 : Int) * (314622477567 : Int) * (81169757707783343351422517248 : Int) = (-18266510291517544333552003125 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge431 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) = N3.frac (-18266510291517544333552003125) (81169757707783343351422517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-1857872119782300000 : Int) * (157311238783 : Int) * (40584878853891671675711258624 : Int) = (-9133255145729742914904403125 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge436 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) = N3.frac (-9133255145729742914904403125) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-426478348437998956869 : Int) * (-1114033755267 : Int) * (519486449329813397449104110387200 : Int) = (475111276050452081639800834579023 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi) = N3.frac (475111276050452081639800834579023) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-426478348437998956869 : Int) * (-1114033755269 : Int) * (519486449329813397449104110387200 : Int) = (475111276051305038336676832492761 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo) = N3.frac (475111276051305038336676832492761) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-18266510291517544333552003125 : Int) * 519486449329813397449104110387200 + (475111276050452081639800834579023 : Int) * 81169757707783343351422517248) * (519486449329813397449104110387200 : Int) = (358205610184739797905068014579023 : Int) * 81169757707783343351422517248 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi)) = N3.frac (358205610184739797905068014579023) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-9133255145729742914904403125 : Int) * 519486449329813397449104110387200 + (475111276051305038336676832492761 : Int) * 40584878853891671675711258624) * (519486449329813397449104110387200 : Int) = (358205610185964329025900472492761 : Int) * 40584878853891671675711258624 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo)) = N3.frac (358205610185964329025900472492761) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G026082F00.g.lo = N3.frac (-83019806429) (549755813888) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G026082F00.g.hi = N3.frac (-166039612855) (1099511627776) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G026082F00.l.lo = N3.frac (-69603809537) (1099511627776) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G026082F00.l.hi = N3.frac (-271889881) (4294967296) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G026082F00.a.lo = N3.frac (793863093797) (1099511627776) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G026082F00.a.hi = N3.frac (793863093799) (1099511627776) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G026082FE.getD 0 dflt).g.lo = q11EdgeS005G026082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G026082FE.getD 0 dflt).g.lo = N3.frac (-83019806429) (549755813888) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G026082FE.getD 0 dflt).g.hi = q11EdgeS005G026082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G026082FE.getD 0 dflt).g.hi = N3.frac (-166039612855) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G026082FE.getD 0 dflt).l.lo = q11EdgeS005G026082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G026082FE.getD 0 dflt).l.lo = N3.frac (-69603809537) (1099511627776) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G026082FE.getD 0 dflt).l.hi = q11EdgeS005G026082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G026082FE.getD 0 dflt).l.hi = N3.frac (-271889881) (4294967296) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G026082FE.getD 0 dflt).a.lo = q11EdgeS005G026082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G026082FE.getD 0 dflt).a.lo = N3.frac (793863093797) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G026082FE.getD 0 dflt).a.hi = q11EdgeS005G026082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G026082FE.getD 0 dflt).a.hi = N3.frac (793863093799) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (317069366046028684966494208 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-1857872119782300000 : Int) * (-271889881 : Int) * (317069366046028684966494208 : Int) = (15785519673775852903321875 : Int) * 2362350866541480161 * 4294967296 := by decide +kernel
  have hBridge479 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) = N3.frac (15785519673775852903321875) (317069366046028684966494208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-1857872119782300000 : Int) * (-69603809537 : Int) * (81169757707783343351422517248 : Int) = (4041093036544676846993596875 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge484 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) = N3.frac (4041093036544676846993596875) (81169757707783343351422517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-426478348437998956869 : Int) * (793863093799 : Int) * (519486449329813397449104110387200 : Int) = (-338565421129277771032759102355331 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi) = N3.frac (-338565421129277771032759102355331) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-426478348437998956869 : Int) * (793863093797 : Int) * (519486449329813397449104110387200 : Int) = (-338565421128424814335883104441593 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo) = N3.frac (-338565421128424814335883104441593) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (317069366046028684966494208 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((15785519673775852903321875 : Int) * 519486449329813397449104110387200 + (-338565421129277771032759102355331 : Int) * 317069366046028684966494208) * (519486449329813397449104110387200 : Int) = (-312702425695763413635956542355331 : Int) * 317069366046028684966494208 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)) = N3.frac (-312702425695763413635956542355331) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (81169757707783343351422517248 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((4041093036544676846993596875 : Int) * 519486449329813397449104110387200 + (-338565421128424814335883104441593 : Int) * 81169757707783343351422517248) * (519486449329813397449104110387200 : Int) = (-312702425694538882515124084441593 : Int) * 81169757707783343351422517248 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)) = N3.frac (-312702425694538882515124084441593) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G026082F01.g.lo = N3.frac (131502628519) (1099511627776) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G026082F01.g.hi = N3.frac (131502628529) (1099511627776) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G026082F01.l.lo = N3.frac (1251691945279) (2199023255552) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G026082F01.l.hi = N3.frac (1251691945289) (2199023255552) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G026082F01.a.lo = N3.frac (1276204867825) (1099511627776) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G026082F01.a.hi = N3.frac (1276204867827) (1099511627776) := by simp only [q11EdgeS005G026082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G026082FE.getD 1 dflt).g.lo = q11EdgeS005G026082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G026082FE.getD 1 dflt).g.lo = N3.frac (131502628519) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G026082FE.getD 1 dflt).g.hi = q11EdgeS005G026082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G026082FE.getD 1 dflt).g.hi = N3.frac (131502628529) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G026082FE.getD 1 dflt).l.lo = q11EdgeS005G026082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G026082FE.getD 1 dflt).l.lo = N3.frac (1251691945279) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G026082FE.getD 1 dflt).l.hi = q11EdgeS005G026082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G026082FE.getD 1 dflt).l.hi = N3.frac (1251691945289) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G026082FE.getD 1 dflt).a.lo = q11EdgeS005G026082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G026082FE.getD 1 dflt).a.lo = N3.frac (1276204867825) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G026082FE.getD 1 dflt).a.hi = q11EdgeS005G026082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G026082FE.getD 1 dflt).a.hi = N3.frac (1276204867827) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-1857872119782300000 : Int) * (1251691945289 : Int) * (162339515415566686702845034496 : Int) = (-72671361490890784568455771875 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) = N3.frac (-72671361490890784568455771875) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-1857872119782300000 : Int) * (1251691945279 : Int) * (162339515415566686702845034496 : Int) = (-72671361490310199531023803125 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) = N3.frac (-72671361490310199531023803125) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-426478348437998956869 : Int) * (1276204867827 : Int) * (519486449329813397449104110387200 : Int) = (-544273744299393710655366018753663 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi) = N3.frac (-544273744299393710655366018753663) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-426478348437998956869 : Int) * (1276204867825 : Int) * (20779457973192535897964164415488 : Int) = (-21770949771941630158339600833597 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo) = N3.frac (-21770949771941630158339600833597) (20779457973192535897964164415488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-72671361490890784568455771875 : Int) * 519486449329813397449104110387200 + (-544273744299393710655366018753663 : Int) * 162339515415566686702845034496) * (519486449329813397449104110387200 : Int) = (-776822101070244221274424488753663 : Int) * 162339515415566686702845034496 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) = N3.frac (-776822101070244221274424488753663) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-72671361490310199531023803125 : Int) * 20779457973192535897964164415488 + (-21770949771941630158339600833597 : Int) * 162339515415566686702845034496) * (20779457973192535897964164415488 : Int) = (-31072884042701335698310647633597 : Int) * 162339515415566686702845034496 * 20779457973192535897964164415488 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) = N3.frac (-31072884042701335698310647633597) (20779457973192535897964164415488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G026082F02.g.lo = N3.frac (504023039675) (549755813888) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G026082F02.g.hi = N3.frac (1008046079355) (1099511627776) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G026082F02.l.lo = N3.frac (2195065340993) (2199023255552) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G026082F02.l.hi = N3.frac (2195065340995) (2199023255552) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G026082F02.a.lo = N3.frac (1438350189177) (1099511627776) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G026082F02.a.hi = N3.frac (1438350189179) (1099511627776) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G026082FE.getD 2 dflt).g.lo = q11EdgeS005G026082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G026082FE.getD 2 dflt).g.lo = N3.frac (504023039675) (549755813888) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G026082FE.getD 2 dflt).g.hi = q11EdgeS005G026082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G026082FE.getD 2 dflt).g.hi = N3.frac (1008046079355) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G026082FE.getD 2 dflt).l.lo = q11EdgeS005G026082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G026082FE.getD 2 dflt).l.lo = N3.frac (2195065340993) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G026082FE.getD 2 dflt).l.hi = q11EdgeS005G026082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G026082FE.getD 2 dflt).l.hi = N3.frac (2195065340995) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G026082FE.getD 2 dflt).a.lo = q11EdgeS005G026082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G026082FE.getD 2 dflt).a.lo = N3.frac (1438350189177) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G026082FE.getD 2 dflt).a.hi = q11EdgeS005G026082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G026082FE.getD 2 dflt).a.hi = N3.frac (1438350189179) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-1857872119782300000 : Int) * (2195065340995 : Int) * (162339515415566686702845034496 : Int) = (-127442209316719932333293390625 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) = N3.frac (-127442209316719932333293390625) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-1857872119782300000 : Int) * (2195065340993 : Int) * (162339515415566686702845034496 : Int) = (-127442209316603815325806996875 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) = N3.frac (-127442209316603815325806996875) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-426478348437998956869 : Int) * (1438350189179 : Int) * (519486449329813397449104110387200 : Int) = (-613425213156543278764730811520551 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi) = N3.frac (-613425213156543278764730811520551) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-426478348437998956869 : Int) * (1438350189177 : Int) * (519486449329813397449104110387200 : Int) = (-613425213155690322067854813606813 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo) = N3.frac (-613425213155690322067854813606813) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-127442209316719932333293390625 : Int) * 519486449329813397449104110387200 + (-613425213156543278764730811520551 : Int) * 162339515415566686702845034496) * (519486449329813397449104110387200 : Int) = (-1021240282970047062231269661520551 : Int) * 162339515415566686702845034496 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)) = N3.frac (-1021240282970047062231269661520551) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-127442209316603815325806996875 : Int) * 519486449329813397449104110387200 + (-613425213155690322067854813606813 : Int) * 162339515415566686702845034496) * (519486449329813397449104110387200 : Int) = (-1021240282968822531110437203606813 : Int) * 162339515415566686702845034496 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)) = N3.frac (-1021240282968822531110437203606813) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G026082F03.g.lo = N3.frac (2282496970093) (1099511627776) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G026082F03.g.hi = N3.frac (2282496970099) (1099511627776) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G026082F03.l.lo = N3.frac (2870062303189) (2199023255552) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G026082F03.l.hi = N3.frac (2870062303191) (2199023255552) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G026082F03.a.lo = N3.frac (757904387873) (549755813888) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G026082F03.a.hi = N3.frac (378952193937) (274877906944) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G026082FE.getD 3 dflt).g.lo = q11EdgeS005G026082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G026082FE.getD 3 dflt).g.lo = N3.frac (2282496970093) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G026082FE.getD 3 dflt).g.hi = q11EdgeS005G026082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G026082FE.getD 3 dflt).g.hi = N3.frac (2282496970099) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G026082FE.getD 3 dflt).l.lo = q11EdgeS005G026082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G026082FE.getD 3 dflt).l.lo = N3.frac (2870062303189) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G026082FE.getD 3 dflt).l.hi = q11EdgeS005G026082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G026082FE.getD 3 dflt).l.hi = N3.frac (2870062303191) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G026082FE.getD 3 dflt).a.lo = q11EdgeS005G026082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G026082FE.getD 3 dflt).a.lo = N3.frac (757904387873) (549755813888) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G026082FE.getD 3 dflt).a.hi = q11EdgeS005G026082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G026082FE.getD 3 dflt).a.hi = N3.frac (378952193937) (274877906944) := hBridge617.trans hBridge606
  have hInt619 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-1857872119782300000 : Int) * (2870062303191 : Int) * (162339515415566686702845034496 : Int) = (-166631522973022917859853728125 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) = N3.frac (-166631522973022917859853728125) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-1857872119782300000 : Int) * (2870062303189 : Int) * (162339515415566686702845034496 : Int) = (-166631522972906800852367334375 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) = N3.frac (-166631522972906800852367334375) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-426478348437998956869 : Int) * (378952193937 : Int) * (129871612332453349362276027596800 : Int) = (-161614905807208041723624986303253 : Int) * 472470173308296032200 * 274877906944 := by decide +kernel
  have hBridge633 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi) = N3.frac (-161614905807208041723624986303253) (129871612332453349362276027596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-426478348437998956869 : Int) * (757904387873 : Int) * (259743224664906698724552055193600 : Int) = (-323229811613989605098811973649637 : Int) * 472470173308296032200 * 549755813888 := by decide +kernel
  have hBridge638 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo) = N3.frac (-323229811613989605098811973649637) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-166631522973022917859853728125 : Int) * 129871612332453349362276027596800 + (-161614905807208041723624986303253 : Int) * 162339515415566686702845034496) * (129871612332453349362276027596800 : Int) = (-294920124185626376011507968803253 : Int) * 162339515415566686702845034496 * 129871612332453349362276027596800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)) = N3.frac (-294920124185626376011507968803253) (129871612332453349362276027596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-166631522972906800852367334375 : Int) * 259743224664906698724552055193600 + (-323229811613989605098811973649637 : Int) * 162339515415566686702845034496) * (259743224664906698724552055193600 : Int) = (-589840248370640486462599708649637 : Int) * 162339515415566686702845034496 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)) = N3.frac (-589840248370640486462599708649637) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G026082F04.g.lo = N3.frac (3852696072515) (1099511627776) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G026082F04.g.hi = N3.frac (3852696076553) (1099511627776) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G026082F04.l.lo = N3.frac (3390809413313) (2199023255552) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G026082F04.l.hi = N3.frac (847702353765) (549755813888) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G026082F04.a.lo = N3.frac (1560753491069) (1099511627776) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G026082F04.a.hi = N3.frac (1560753491071) (1099511627776) := by simp only [q11EdgeS005G026082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G026082FE.getD 4 dflt).g.lo = q11EdgeS005G026082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G026082FE.getD 4 dflt).g.lo = N3.frac (3852696072515) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G026082FE.getD 4 dflt).g.hi = q11EdgeS005G026082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G026082FE.getD 4 dflt).g.hi = N3.frac (3852696076553) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G026082FE.getD 4 dflt).l.lo = q11EdgeS005G026082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G026082FE.getD 4 dflt).l.lo = N3.frac (3390809413313) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G026082FE.getD 4 dflt).l.hi = q11EdgeS005G026082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G026082FE.getD 4 dflt).l.hi = N3.frac (847702353765) (549755813888) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G026082FE.getD 4 dflt).a.lo = q11EdgeS005G026082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G026082FE.getD 4 dflt).a.lo = N3.frac (1560753491069) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G026082FE.getD 4 dflt).a.hi = q11EdgeS005G026082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G026082FE.getD 4 dflt).a.hi = N3.frac (1560753491071) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-1857872119782300000 : Int) * (847702353765 : Int) * (40584878853891671675711258624 : Int) = (-49216330279182054043292484375 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge671 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.hi) = N3.frac (-49216330279182054043292484375) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-1857872119782300000 : Int) * (3390809413313 : Int) * (162339515415566686702845034496 : Int) = (-196865321015300010133804996875 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.lo) = N3.frac (-196865321015300010133804996875) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-426478348437998956869 : Int) * (1560753491071 : Int) * (519486449329813397449104110387200 : Int) = (-665627571190801231726748105616699 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.hi) = N3.frac (-665627571190801231726748105616699) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-426478348437998956869 : Int) * (1560753491069 : Int) * (519486449329813397449104110387200 : Int) = (-665627571189948275029872107702961 : Int) * 472470173308296032200 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.lo) = N3.frac (-665627571189948275029872107702961) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-49216330279182054043292484375 : Int) * 519486449329813397449104110387200 + (-665627571190801231726748105616699 : Int) * 40584878853891671675711258624) * (519486449329813397449104110387200 : Int) = (-1295596598764331523480891905616699 : Int) * 40584878853891671675711258624 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.hi)) = N3.frac (-1295596598764331523480891905616699) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-196865321015300010133804996875 : Int) * 519486449329813397449104110387200 + (-665627571189948275029872107702961 : Int) * 162339515415566686702845034496) * (519486449329813397449104110387200 : Int) = (-1295596598438908307458048097702961 : Int) * 162339515415566686702845034496 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.lo)) = N3.frac (-1295596598438908307458048097702961) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G026082E0.g.lo = N3.frac (-11431268943) (274877906944) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G026082E0.g.hi = N3.frac (-22862537885) (549755813888) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G026082E0.l.lo = N3.frac (-738795338641) (2199023255552) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G026082E0.l.hi = N3.frac (-738795338639) (2199023255552) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G026082E0.a.lo = N3.frac (93029965883) (549755813888) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G026082E0.a.hi = N3.frac (23257491471) (137438953472) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-1857872119782300000 : Int) * (-738795338639 : Int) * (162339515415566686702845034496 : Int) = (42893351933828784358071553125 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) = N3.frac (42893351933828784358071553125) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-1857872119782300000 : Int) * (-738795338641 : Int) * (162339515415566686702845034496 : Int) = (42893351933944901365557946875 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) = N3.frac (42893351933944901365557946875) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-426478348437998956869 : Int) * (23257491471 : Int) * (64935806166226674681138013798400 : Int) = (-9918816551362926911687664364299 : Int) * 472470173308296032200 * 137438953472 := by decide +kernel
  have hBridge717 : (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi) = N3.frac (-9918816551362926911687664364299) (64935806166226674681138013798400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-426478348437998956869 : Int) * (93029965883 : Int) * (259743224664906698724552055193600 : Int) = (-39675266205025229298312658500327 : Int) * 472470173308296032200 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo) = N3.frac (-39675266205025229298312658500327) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((42893351933828784358071553125 : Int) * 64935806166226674681138013798400 + (-9918816551362926911687664364299 : Int) * 162339515415566686702845034496) * (64935806166226674681138013798400 : Int) = (7238524222168586831540956885701 : Int) * 162339515415566686702845034496 * 64935806166226674681138013798400 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)) = N3.frac (7238524222168586831540956885701) (64935806166226674681138013798400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((42893351933944901365557946875 : Int) * 259743224664906698724552055193600 + (-39675266205025229298312658500327 : Int) * 162339515415566686702845034496) * (259743224664906698724552055193600 : Int) = (28954096889286612886580056499673 : Int) * 162339515415566686702845034496 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)) = N3.frac (28954096889286612886580056499673) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G026082E2.g.lo = N3.frac (-156143617171) (549755813888) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G026082E2.g.hi = N3.frac (-156143617169) (549755813888) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G026082E2.l.lo = N3.frac (1532269880491) (2199023255552) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G026082E2.l.hi = N3.frac (1532269880493) (2199023255552) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G026082E2.a.lo = N3.frac (-83303425665) (68719476736) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G026082E2.a.hi = N3.frac (-666427405319) (549755813888) := by simp only [q11EdgeS005G026082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-1857872119782300000 : Int) * (1532269880493 : Int) * (162339515415566686702845034496 : Int) = (-88961296592190668818021059375 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.hi) = N3.frac (-88961296592190668818021059375) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-1857872119782300000 : Int) * (1532269880491 : Int) * (162339515415566686702845034496 : Int) = (-88961296592074551810534665625 : Int) * 2362350866541480161 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.lo) = N3.frac (-88961296592074551810534665625) (162339515415566686702845034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-426478348437998956869 : Int) * (-666427405319 : Int) * (259743224664906698724552055193600 : Int) = (284216859174268041370636262186211 : Int) * 472470173308296032200 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.hi) = N3.frac (284216859174268041370636262186211) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (6493580616622667468113801379840 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-426478348437998956869 : Int) * (-83303425665 : Int) * (6493580616622667468113801379840 : Int) = (7105421479367362992976856528577 : Int) * 472470173308296032200 * 68719476736 := by decide +kernel
  have hBridge758 : (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.lo) = N3.frac (7105421479367362992976856528577) (6493580616622667468113801379840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-88961296592190668818021059375 : Int) * 259743224664906698724552055193600 + (284216859174268041370636262186211 : Int) * 162339515415566686702845034496) * (259743224664906698724552055193600 : Int) = (141878784626762971261802567186211 : Int) * 162339515415566686702845034496 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.hi)) = N3.frac (141878784626762971261802567186211) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (162339515415566686702845034496 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (6493580616622667468113801379840 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (6493580616622667468113801379840 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-88961296592074551810534665625 : Int) * 6493580616622667468113801379840 + (7105421479367362992976856528577 : Int) * 162339515415566686702845034496) * (6493580616622667468113801379840 : Int) = (3546969615684380920555469903577 : Int) * 162339515415566686702845034496 * 6493580616622667468113801379840 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.lo)) = N3.frac (3546969615684380920555469903577) (6493580616622667468113801379840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (2029243942694583583785562931200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((865920477632987642975774342031 : Int) * 519486449329813397449104110387200 - (280701856605733026619947040870719 : Int) * 2029243942694583583785562931200) * (519486449329813397449104110387200 : Int) = (-59026214331688190018148809310783 : Int) * 2029243942694583583785562931200 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))) = N3.frac (-59026214331688190018148809310783) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((110837821137634683861315344736837 : Int) * 519486449329813397449104110387200 - (280701856604508495499114582956981 : Int) * 259743224664906698724552055193600) * (519486449329813397449104110387200 : Int) = (-59026214329239127776483893483307 : Int) * 259743224664906698724552055193600 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))) = N3.frac (-59026214329239127776483893483307) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-59026214331688190018148809310783 : Int) * (16233951541556668670284503449600000000000000 : Int) = (-137727833440605776709013888391827 : Int) * 93750000000 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)))) = N3.frac (-137727833440605776709013888391827) (16233951541556668670284503449600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-59026214329239127776483893483307 : Int) * (16233951541556668670284503449600000000000000 : Int) = (-137727833434891298145129084794383 : Int) * 93750000000 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)))) = N3.frac (-137727833434891298145129084794383) (16233951541556668670284503449600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 16233951541556668670284503449600000000000000 + (-137727833440605776709013888391827 : Int) * 1) * (16233951541556668670284503449600000000000000 : Int) = (-137727833440605776709013888391827 : Int) * 1 * 16233951541556668670284503449600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) = N3.frac (-137727833440605776709013888391827) (16233951541556668670284503449600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 16233951541556668670284503449600000000000000 + (-137727833434891298145129084794383 : Int) * 1) * (16233951541556668670284503449600000000000000 : Int) = (-137727833434891298145129084794383 : Int) * 1 * 16233951541556668670284503449600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) = N3.frac (-137727833434891298145129084794383) (16233951541556668670284503449600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((280701856604508495499114582956981 : Int) * 259743224664906698724552055193600 - (161418393694511888738131694560761 : Int) * 519486449329813397449104110387200) * (519486449329813397449104110387200 : Int) = (-42134930784515281977148806164541 : Int) * 519486449329813397449104110387200 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))) = N3.frac (-42134930784515281977148806164541) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (103897289865962679489820822077440 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((280701856605733026619947040870719 : Int) * 64935806166226674681138013798400 - (40354598423335565385445193900973 : Int) * 519486449329813397449104110387200) * (103897289865962679489820822077440 : Int) = (-8426986156190299292722902067413 : Int) * 519486449329813397449104110387200 * 64935806166226674681138013798400 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))) = N3.frac (-8426986156190299292722902067413) (103897289865962679489820822077440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-42134930784515281977148806164541 : Int) * (1 : Int) = (0 : Int) * 1 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (103897289865962679489820822077440 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-8426986156190299292722902067413 : Int) * (1 : Int) = (0 : Int) * 1 * 103897289865962679489820822077440 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-137727833440605776709013888391827 : Int) * 1 + (0 : Int) * 16233951541556668670284503449600000000000000) * (16233951541556668670284503449600000000000000 : Int) = (-137727833440605776709013888391827 : Int) * 16233951541556668670284503449600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) = N3.frac (-137727833440605776709013888391827) (16233951541556668670284503449600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-137727833434891298145129084794383 : Int) * 1 + (0 : Int) * 16233951541556668670284503449600000000000000) * (16233951541556668670284503449600000000000000 : Int) = (-137727833434891298145129084794383 : Int) * 16233951541556668670284503449600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) = N3.frac (-137727833434891298145129084794383) (16233951541556668670284503449600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((40354598423335565385445193900973 : Int) * 51948644932981339744910411038720 - (35001525566144851078584619326477 : Int) * 64935806166226674681138013798400) * (259743224664906698724552055193600 : Int) = (-13589234137381993851142321028493 : Int) * 64935806166226674681138013798400 * 51948644932981339744910411038720 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))) = N3.frac (-13589234137381993851142321028493) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((161418393694511888738131694560761 : Int) * 64935806166226674681138013798400 - (43751906956482944390749173168879 : Int) * 259743224664906698724552055193600) * (51948644932981339744910411038720 : Int) = (-2717846826283977764972999622951 : Int) * 259743224664906698724552055193600 * 64935806166226674681138013798400 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))) = N3.frac (-2717846826283977764972999622951) (51948644932981339744910411038720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (1298716123324533493622760275968000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-13589234137381993851142321028493 : Int) * (1298716123324533493622760275968000000000000 : Int) = (-19514621520245476253237928138594694822243 : Int) * 15000000000 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)))) = N3.frac (-19514621520245476253237928138594694822243) (1298716123324533493622760275968000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (259743224664906698724552055193600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-2717846826283977764972999622951 : Int) * (259743224664906698724552055193600000000000 : Int) = (-3902924302336736454331048017267281804201 : Int) * 15000000000 * 51948644932981339744910411038720 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)))) = N3.frac (-3902924302336736454331048017267281804201) (259743224664906698724552055193600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (1298716123324533493622760275968000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-137727833440605776709013888391827 : Int) * 1298716123324533493622760275968000000000000 + (-19514621520245476253237928138594694822243 : Int) * 16233951541556668670284503449600000000000000) * (32467903083113337340569006899200000000000000 : Int) = (-487865538281592573212159756882895147339729 : Int) * 16233951541556668670284503449600000000000000 * 1298716123324533493622760275968000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) = N3.frac (-487865538281592573212159756882895147339729) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (259743224664906698724552055193600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-137727833434891298145129084794383 : Int) * 259743224664906698724552055193600000000000 + (-3902924302336736454331048017267281804201 : Int) * 16233951541556668670284503449600000000000000) * (32467903083113337340569006899200000000000000 : Int) = (-487865538067547723661163598448668395113891 : Int) * 16233951541556668670284503449600000000000000 * 259743224664906698724552055193600000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) = N3.frac (-487865538067547723661163598448668395113891) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((43751906956482944390749173168879 : Int) * 10389728986596267948982082207744 - (7304271997448093323974437613069 : Int) * 64935806166226674681138013798400) * (259743224664906698724552055193600 : Int) = (-7599172110270555536364247651209 : Int) * 64935806166226674681138013798400 * 10389728986596267948982082207744 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))) = N3.frac (-7599172110270555536364247651209) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (2029243942694583583785562931200 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((35001525566144851078584619326477 : Int) * 2029243942694583583785562931200 - (1426615624496797402648005557577 : Int) * 51948644932981339744910411038720) * (259743224664906698724552055193600 : Int) = (-7599172104865812146021614737471 : Int) * 51948644932981339744910411038720 * 2029243942694583583785562931200 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))) = N3.frac (-7599172104865812146021614737471) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-7599172110270555536364247651209 : Int) * (32467903083113337340569006899200000000000000 : Int) = (-524188699878767771575748932079803840165187 : Int) * 375000000000 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)))) = N3.frac (-524188699878767771575748932079803840165187) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-7599172104865812146021614737471 : Int) * (32467903083113337340569006899200000000000000 : Int) = (-524188699505950131726136374766440095412053 : Int) * 375000000000 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)))) = N3.frac (-524188699505950131726136374766440095412053) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (8116975770778334335142251724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-487865538281592573212159756882895147339729 : Int) * 32467903083113337340569006899200000000000000 + (-524188699878767771575748932079803840165187 : Int) * 32467903083113337340569006899200000000000000) * (8116975770778334335142251724800000000000000 : Int) = (-253013559540090086196977172240674746876229 : Int) * 32467903083113337340569006899200000000000000 * 32467903083113337340569006899200000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) = N3.frac (-253013559540090086196977172240674746876229) (8116975770778334335142251724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (4058487885389167167571125862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-487865538067547723661163598448668395113891 : Int) * 32467903083113337340569006899200000000000000 + (-524188699505950131726136374766440095412053 : Int) * 32467903083113337340569006899200000000000000) * (4058487885389167167571125862400000000000000 : Int) = (-126506779696687231923412496651888561315743 : Int) * 32467903083113337340569006899200000000000000 * 32467903083113337340569006899200000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) = N3.frac (-126506779696687231923412496651888561315743) (4058487885389167167571125862400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (2029243942694583583785562931200 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((1426615624496797402648005557577 : Int) * 519486449329813397449104110387200 - (371412380128521291700730675020629 : Int) * 2029243942694583583785562931200) * (519486449329813397449104110387200 : Int) = (-6198780257341156622841252280917 : Int) * 2029243942694583583785562931200 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))) = N3.frac (-6198780257341156622841252280917) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((7304271997448093323974437613069 : Int) * 519486449329813397449104110387200 - (371412380127296760579898217106891 : Int) * 10389728986596267948982082207744) * (519486449329813397449104110387200 : Int) = (-6198780254892094381176336453441 : Int) * 10389728986596267948982082207744 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))) = N3.frac (-6198780254892094381176336453441) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (1298716123324533493622760275968000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-6198780257341156622841252280917 : Int) * (1298716123324533493622760275968000000000000 : Int) = (-10779852096563082937303534097203821412843 : Int) * 7500000000 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)))) = N3.frac (-10779852096563082937303534097203821412843) (1298716123324533493622760275968000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (1298716123324533493622760275968000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-6198780254892094381176336453441 : Int) * (1298716123324533493622760275968000000000000 : Int) = (-10779852092304095258371193986040314711039 : Int) * 7500000000 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)))) = N3.frac (-10779852092304095258371193986040314711039) (1298716123324533493622760275968000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (8116975770778334335142251724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (1298716123324533493622760275968000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-253013559540090086196977172240674746876229 : Int) * 1298716123324533493622760275968000000000000 + (-10779852096563082937303534097203821412843 : Int) * 8116975770778334335142251724800000000000000) * (32467903083113337340569006899200000000000000 : Int) = (-1281550540574437418220497041392794522825991 : Int) * 8116975770778334335142251724800000000000000 * 1298716123324533493622760275968000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))))) = N3.frac (-1281550540574437418220497041392794522825991) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (4058487885389167167571125862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (1298716123324533493622760275968000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-126506779696687231923412496651888561315743 : Int) * 1298716123324533493622760275968000000000000 + (-10779852092304095258371193986040314711039 : Int) * 4058487885389167167571125862400000000000000) * (32467903083113337340569006899200000000000000 : Int) = (-1281550539881100236846579822866116358301919 : Int) * 4058487885389167167571125862400000000000000 * 1298716123324533493622760275968000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))))) = N3.frac (-1281550539881100236846579822866116358301919) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((371412380127296760579898217106891 : Int) * 519486449329813397449104110387200 - (371114117913740023962054902213823 : Int) * 519486449329813397449104110387200) * (129871612332453349362276027596800 : Int) = (74565553389184154460828723267 : Int) * 519486449329813397449104110387200 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo))) = N3.frac (74565553389184154460828723267) (129871612332453349362276027596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (103897289865962679489820822077440 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (16233951541556668670284503449600 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((371412380128521291700730675020629 : Int) * 103897289865962679489820822077440 - (74222823582354468798661904860017 : Int) * 519486449329813397449104110387200) * (16233951541556668670284503449600 : Int) = (9320694273404615856910960017 : Int) * 519486449329813397449104110387200 * 103897289865962679489820822077440 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi))) = N3.frac (9320694273404615856910960017) (16233951541556668670284503449600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (4058487885389167167571125862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (74565553389184154460828723267 : Int) * (4058487885389167167571125862400000000000000 : Int) = (1998722240095029754854048004142533407259 : Int) * 93750000000 * 129871612332453349362276027596800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)))) = N3.frac (1998722240095029754854048004142533407259) (4058487885389167167571125862400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (16233951541556668670284503449600 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (507310985673645895946390732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (9320694273404615856910960017 : Int) * (507310985673645895946390732800000000000000 : Int) = (249840282685844365110401551136576562009 : Int) * 93750000000 * 16233951541556668670284503449600 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)))) = N3.frac (249840282685844365110401551136576562009) (507310985673645895946390732800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (4058487885389167167571125862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-1281550540574437418220497041392794522825991 : Int) * 4058487885389167167571125862400000000000000 + (1998722240095029754854048004142533407259 : Int) * 32467903083113337340569006899200000000000000) * (32467903083113337340569006899200000000000000 : Int) = (-1265560762653677180181664657359654255567919 : Int) * 32467903083113337340569006899200000000000000 * 4058487885389167167571125862400000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo))))) = N3.frac (-1265560762653677180181664657359654255567919) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (507310985673645895946390732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-1281550539881100236846579822866116358301919 : Int) * 507310985673645895946390732800000000000000 + (249840282685844365110401551136576562009 : Int) * 32467903083113337340569006899200000000000000) * (32467903083113337340569006899200000000000000 : Int) = (-1265560761789206197479514123593375458333343 : Int) * 32467903083113337340569006899200000000000000 * 507310985673645895946390732800000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi))))) = N3.frac (-1265560761789206197479514123593375458333343) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (103897289865962679489820822077440 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((74222823582354468798661904860017 : Int) * 519486449329813397449104110387200 - (366241570376788068309826043391291 : Int) * 103897289865962679489820822077440) * (259743224664906698724552055193600 : Int) = (2436273767492137841741740454397 : Int) * 103897289865962679489820822077440 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo))) = N3.frac (2436273767492137841741740454397) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((371114117913740023962054902213823 : Int) * 519486449329813397449104110387200 - (366241570368317835921842615477553 : Int) * 519486449329813397449104110387200) * (51948644932981339744910411038720 : Int) = (487254754542218804021228673627 : Int) * 519486449329813397449104110387200 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi))) = N3.frac (487254754542218804021228673627) (51948644932981339744910411038720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (8116975770778334335142251724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (2436273767492137841741740454397 : Int) * (8116975770778334335142251724800000000000000 : Int) = (76133555233317216298598676585992336515201 : Int) * 93750000000 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)))) = N3.frac (76133555233317216298598676585992336515201) (8116975770778334335142251724800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (1623395154155666867028450344960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (487254754542218804021228673627 : Int) * (1623395154155666867028450344960000000000000 : Int) = (15226711079281919374149323116170007108791 : Int) * 93750000000 * 51948644932981339744910411038720 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)))) = N3.frac (15226711079281919374149323116170007108791) (1623395154155666867028450344960000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (8116975770778334335142251724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (6493580616622667468113801379840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-1265560762653677180181664657359654255567919 : Int) * 8116975770778334335142251724800000000000000 + (76133555233317216298598676585992336515201 : Int) * 32467903083113337340569006899200000000000000) * (6493580616622667468113801379840000000000000 : Int) = (-192205308344081662997453990203136981901423 : Int) * 32467903083113337340569006899200000000000000 * 8116975770778334335142251724800000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo))))) = N3.frac (-192205308344081662997453990203136981901423) (6493580616622667468113801379840000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (1623395154155666867028450344960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-1265560761789206197479514123593375458333343 : Int) * 1623395154155666867028450344960000000000000 + (15226711079281919374149323116170007108791 : Int) * 32467903083113337340569006899200000000000000) * (32467903083113337340569006899200000000000000 : Int) = (-961026540203567809996527661269975316157523 : Int) * 32467903083113337340569006899200000000000000 * 1623395154155666867028450344960000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi))))) = N3.frac (-961026540203567809996527661269975316157523) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((366241570368317835921842615477553 : Int) * 519486449329813397449104110387200 - (358205610185964329025900472492761 : Int) * 519486449329813397449104110387200) * (64935806166226674681138013798400 : Int) = (1004495022794188361992767873099 : Int) * 519486449329813397449104110387200 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))) = N3.frac (1004495022794188361992767873099) (64935806166226674681138013798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((366241570376788068309826043391291 : Int) * 519486449329813397449104110387200 - (358205610184739797905068014579023 : Int) * 519486449329813397449104110387200) * (129871612332453349362276027596800 : Int) = (2008990048012067601189507203067 : Int) * 519486449329813397449104110387200 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))) = N3.frac (2008990048012067601189507203067) (129871612332453349362276027596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (2029243942694583583785562931200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (1004495022794188361992767873099 : Int) * (2029243942694583583785562931200000000000000 : Int) = (31390469461983554638009266580346160708967 : Int) * 93750000000 * 64935806166226674681138013798400 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo)))) = N3.frac (31390469461983554638009266580346160708967) (2029243942694583583785562931200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (4058487885389167167571125862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (2008990048012067601189507203067 : Int) * (4058487885389167167571125862400000000000000 : Int) = (62780938999707449187834744228780580932311 : Int) * 93750000000 * 129871612332453349362276027596800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi)))) = N3.frac (62780938999707449187834744228780580932311) (4058487885389167167571125862400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (6493580616622667468113801379840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (2029243942694583583785562931200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-192205308344081662997453990203136981901423 : Int) * 2029243942694583583785562931200000000000000 + (31390469461983554638009266580346160708967 : Int) * 6493580616622667468113801379840000000000000) * (32467903083113337340569006899200000000000000 : Int) = (-458779030328671440779121685730146338163643 : Int) * 6493580616622667468113801379840000000000000 * 2029243942694583583785562931200000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))))) = N3.frac (-458779030328671440779121685730146338163643) (32467903083113337340569006899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (4058487885389167167571125862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (6493580616622667468113801379840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-961026540203567809996527661269975316157523 : Int) * 4058487885389167167571125862400000000000000 + (62780938999707449187834744228780580932311 : Int) * 32467903083113337340569006899200000000000000) * (6493580616622667468113801379840000000000000 : Int) = (-91755805641181643298769941487946133739807 : Int) * 32467903083113337340569006899200000000000000 * 4058487885389167167571125862400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))))) = N3.frac (-91755805641181643298769941487946133739807) (6493580616622667468113801379840000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-776822101070244221274424488753663 : Int) * 519486449329813397449104110387200 - (-312702425694538882515124084441593 : Int) * 519486449329813397449104110387200) * (51948644932981339744910411038720 : Int) = (-46411967537570533875930040431207 : Int) * 519486449329813397449104110387200 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo))) = N3.frac (-46411967537570533875930040431207) (51948644932981339744910411038720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-31072884042701335698310647633597 : Int) * 519486449329813397449104110387200 - (-312702425695763413635956542355331 : Int) * 20779457973192535897964164415488) * (259743224664906698724552055193600 : Int) = (-232059837685884989410904824242297 : Int) * 20779457973192535897964164415488 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi))) = N3.frac (-232059837685884989410904824242297) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (51948644932981339744910411038720 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (3246790308311333734056900689920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-46411967537570533875930040431207 : Int) * (3246790308311333734056900689920000000000000 : Int) = (-2257310101942233536465370398447768171021579 : Int) * 187500000000 * 51948644932981339744910411038720 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)))) = N3.frac (-2257310101942233536465370398447768171021579) (3246790308311333734056900689920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-232059837685884989410904824242297 : Int) * (16233951541556668670284503449600000000000000 : Int) = (-11286550509615466851129752050356807623412309 : Int) * 187500000000 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)))) = N3.frac (-11286550509615466851129752050356807623412309) (16233951541556668670284503449600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (3246790308311333734056900689920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (3246790308311333734056900689920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 3246790308311333734056900689920000000000000 + (-2257310101942233536465370398447768171021579 : Int) * 1) * (3246790308311333734056900689920000000000000 : Int) = (-2257310101942233536465370398447768171021579 : Int) * 1 * 3246790308311333734056900689920000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo))))) = N3.frac (-2257310101942233536465370398447768171021579) (3246790308311333734056900689920000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 16233951541556668670284503449600000000000000 + (-11286550509615466851129752050356807623412309 : Int) * 1) * (16233951541556668670284503449600000000000000 : Int) = (-11286550509615466851129752050356807623412309 : Int) * 1 * 16233951541556668670284503449600000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi))))) = N3.frac (-11286550509615466851129752050356807623412309) (16233951541556668670284503449600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-1021240282970047062231269661520551 : Int) * 20779457973192535897964164415488 - (-31072884042701335698310647633597 : Int) * 519486449329813397449104110387200) * (259743224664906698724552055193600 : Int) = (-122209090951256834886751735340313 : Int) * 519486449329813397449104110387200 * 20779457973192535897964164415488 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo))) = N3.frac (-122209090951256834886751735340313) (259743224664906698724552055193600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-1021240282968822531110437203606813 : Int) * 519486449329813397449104110387200 - (-776822101070244221274424488753663 : Int) * 519486449329813397449104110387200) * (10389728986596267948982082207744 : Int) = (-4888363637971566196720254297063 : Int) * 519486449329813397449104110387200 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi))) = N3.frac (-4888363637971566196720254297063) (10389728986596267948982082207744) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (25974322466490669872455205519360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-122209090951256834886751735340313 : Int) * (25974322466490669872455205519360000000000000 : Int) = (-2656331406647980338272162763097696025030951 : Int) * 300000000000 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)))) = N3.frac (-2656331406647980338272162763097696025030951) (25974322466490669872455205519360000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (10389728986596267948982082207744 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (1038972898659626794898208220774400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-4888363637971566196720254297063 : Int) * (1038972898659626794898208220774400000000000 : Int) = (-106253256264208437332970046234510113738201 : Int) * 300000000000 * 10389728986596267948982082207744 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)))) = N3.frac (-106253256264208437332970046234510113738201) (1038972898659626794898208220774400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (3246790308311333734056900689920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (25974322466490669872455205519360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (25974322466490669872455205519360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-2257310101942233536465370398447768171021579 : Int) * 25974322466490669872455205519360000000000000 + (-2656331406647980338272162763097696025030951 : Int) * 3246790308311333734056900689920000000000000) * (25974322466490669872455205519360000000000000 : Int) = (-20714812222185848629995125950679841393203583 : Int) * 3246790308311333734056900689920000000000000 * 25974322466490669872455205519360000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo))))) = N3.frac (-20714812222185848629995125950679841393203583) (25974322466490669872455205519360000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (1038972898659626794898208220774400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (129871612332453349362276027596800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-11286550509615466851129752050356807623412309 : Int) * 1038972898659626794898208220774400000000000 + (-106253256264208437332970046234510113738201 : Int) * 16233951541556668670284503449600000000000000) * (129871612332453349362276027596800000000000000 : Int) = (-103574061109949789475659272182168225204573597 : Int) * 16233951541556668670284503449600000000000000 * 1038972898659626794898208220774400000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi))))) = N3.frac (-103574061109949789475659272182168225204573597) (129871612332453349362276027596800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-294920124185626376011507968803253 : Int) * 519486449329813397449104110387200 - (-1021240282968822531110437203606813 : Int) * 129871612332453349362276027596800) * (519486449329813397449104110387200 : Int) = (-158440213773682972935594671606199 : Int) * 129871612332453349362276027596800 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo))) = N3.frac (-158440213773682972935594671606199) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-589840248370640486462599708649637 : Int) * 519486449329813397449104110387200 - (-1021240282970047062231269661520551 : Int) * 259743224664906698724552055193600) * (519486449329813397449104110387200 : Int) = (-158440213771233910693929755778723 : Int) * 259743224664906698724552055193600 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi))) = N3.frac (-158440213771233910693929755778723) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-158440213773682972935594671606199 : Int) * (259743224664906698724552055193600000000000000 : Int) = (-353191532180876974941894117927025050473211 : Int) * 500000000000 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)))) = N3.frac (-353191532180876974941894117927025050473211) (259743224664906698724552055193600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-158440213771233910693929755778723 : Int) * (259743224664906698724552055193600000000000000 : Int) = (-353191532175417577829646343851928333361847 : Int) * 500000000000 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)))) = N3.frac (-353191532175417577829646343851928333361847) (259743224664906698724552055193600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (25974322466490669872455205519360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-20714812222185848629995125950679841393203583 : Int) * 259743224664906698724552055193600000000000000 + (-353191532180876974941894117927025050473211 : Int) * 25974322466490669872455205519360000000000000) * (259743224664906698724552055193600000000000000 : Int) = (-207501313754039363274893153624725438982509041 : Int) * 25974322466490669872455205519360000000000000 * 259743224664906698724552055193600000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo))))) = N3.frac (-207501313754039363274893153624725438982509041) (259743224664906698724552055193600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (129871612332453349362276027596800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-103574061109949789475659272182168225204573597 : Int) * 259743224664906698724552055193600000000000000 + (-353191532175417577829646343851928333361847 : Int) * 129871612332453349362276027596800000000000000) * (259743224664906698724552055193600000000000000 : Int) = (-207501313752074996529148190708188378742509041 : Int) * 129871612332453349362276027596800000000000000 * 259743224664906698724552055193600000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi))))) = N3.frac (-207501313752074996529148190708188378742509041) (259743224664906698724552055193600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-1295596598764331523480891905616699 : Int) * 259743224664906698724552055193600 - (-589840248370640486462599708649637 : Int) * 519486449329813397449104110387200) * (20779457973192535897964164415488 : Int) = (-4636644080922022022227699532697 : Int) * 519486449329813397449104110387200 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo))) = N3.frac (-4636644080922022022227699532697) (20779457973192535897964164415488) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-1295596598438908307458048097702961 : Int) * 129871612332453349362276027596800 - (-294920124185626376011507968803253 : Int) * 519486449329813397449104110387200) * (519486449329813397449104110387200 : Int) = (-115916101696402803412016222489949 : Int) * 519486449329813397449104110387200 * 129871612332453349362276027596800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi))) = N3.frac (-115916101696402803412016222489949) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-4636644080922022022227699532697 : Int) * (1 : Int) = (0 : Int) * 1 * 20779457973192535897964164415488 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-115916101696402803412016222489949 : Int) * (1 : Int) = (0 : Int) * 1 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-207501313754039363274893153624725438982509041 : Int) * 1 + (0 : Int) * 259743224664906698724552055193600000000000000) * (259743224664906698724552055193600000000000000 : Int) = (-207501313754039363274893153624725438982509041 : Int) * 259743224664906698724552055193600000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo))))) = N3.frac (-207501313754039363274893153624725438982509041) (259743224664906698724552055193600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-207501313752074996529148190708188378742509041 : Int) * 1 + (0 : Int) * 259743224664906698724552055193600000000000000) * (259743224664906698724552055193600000000000000 : Int) = (-207501313752074996529148190708188378742509041 : Int) * 259743224664906698724552055193600000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi))))) = N3.frac (-207501313752074996529148190708188378742509041) (259743224664906698724552055193600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (2029243942694583583785562931200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((865920477632987642975774342031 : Int) * 519486449329813397449104110387200 - (358205610185964329025900472492761 : Int) * 2029243942694583583785562931200) * (20779457973192535897964164415488 : Int) = (-5461198716476779696964089637313 : Int) * 2029243942694583583785562931200 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))) = N3.frac (-5461198716476779696964089637313) (20779457973192535897964164415488) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((110837821137634683861315344736837 : Int) * 519486449329813397449104110387200 - (358205610184739797905068014579023 : Int) * 259743224664906698724552055193600) * (519486449329813397449104110387200 : Int) = (-136529967909470430182437325105349 : Int) * 259743224664906698724552055193600 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))) = N3.frac (-136529967909470430182437325105349) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (6493580616622667468113801379840 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((7238524222168586831540956885701 : Int) * 6493580616622667468113801379840 - (3546969615684380920555469903577 : Int) * 64935806166226674681138013798400) * (64935806166226674681138013798400 : Int) = (-28231171934675222374013742150069 : Int) * 64935806166226674681138013798400 * 6493580616622667468113801379840 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.lo))) = N3.frac (-28231171934675222374013742150069) (64935806166226674681138013798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((28954096889286612886580056499673 : Int) * 259743224664906698724552055193600 - (141878784626762971261802567186211 : Int) * 259743224664906698724552055193600) * (129871612332453349362276027596800 : Int) = (-56462343868738179187611255343269 : Int) * 259743224664906698724552055193600 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.hi))) = N3.frac (-56462343868738179187611255343269) (129871612332453349362276027596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-5461198716476779696964089637313 : Int) * 64935806166226674681138013798400 + (-28231171934675222374013742150069 : Int) * 20779457973192535897964164415488) * (519486449329813397449104110387200 : Int) = (-362379343389321271416212178133377 : Int) * 20779457973192535897964164415488 * 64935806166226674681138013798400 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.lo)))) = N3.frac (-362379343389321271416212178133377) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (129871612332453349362276027596800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-136529967909470430182437325105349 : Int) * 129871612332453349362276027596800 + (-56462343868738179187611255343269 : Int) * 519486449329813397449104110387200) * (20779457973192535897964164415488 : Int) = (-14495173735376925877315293859137 : Int) * 519486449329813397449104110387200 * 129871612332453349362276027596800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.hi)))) = N3.frac (-14495173735376925877315293859137) (20779457973192535897964164415488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (1548190263896624438312960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-1857872119782300000 : Int) * (157148464642155793327314923 : Int) * (1548190263896624438312960000000000000000 : Int) = (-2919617511252558043667031136942903012629 : Int) * 2362350866541480161 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G026082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-2919617511252558043667031136942903012629) (1548190263896624438312960000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (12385522111172995506503680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-1857872119782300000 : Int) * (1257187716482548928405104471 : Int) * (12385522111172995506503680000000000000000 : Int) = (-23356940077857023547414687606444572766633 : Int) * 2362350866541480161 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G026082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-23356940077857023547414687606444572766633) (12385522111172995506503680000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (259743224664906698724552055193600 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-312702425695763413635956542355331 : Int) * 259743224664906698724552055193600 - (28954096889286612886580056499673 : Int) * 519486449329813397449104110387200) * (519486449329813397449104110387200 : Int) = (-370610619474336639409116655354677 : Int) * 519486449329813397449104110387200 * 259743224664906698724552055193600 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo))) = N3.frac (-370610619474336639409116655354677) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (64935806166226674681138013798400 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-312702425694538882515124084441593 : Int) * 64935806166226674681138013798400 - (7238524222168586831540956885701 : Int) * 519486449329813397449104110387200) * (519486449329813397449104110387200 : Int) = (-370610619471887577167451739527201 : Int) * 519486449329813397449104110387200 * 64935806166226674681138013798400 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi))) = N3.frac (-370610619471887577167451739527201) (519486449329813397449104110387200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (1548190263896624438312960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (3170693660460286849664942080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-2919617511252558043667031136942903012629 : Int) * 519486449329813397449104110387200 + (-370610619474336639409116655354677 : Int) * 1548190263896624438312960000000000000000) * (3170693660460286849664942080000000000000000 : Int) = (-8241404369797781838573614041864076356192317 : Int) * 1548190263896624438312960000000000000000 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)))) = N3.frac (-8241404369797781838573614041864076356192317) (3170693660460286849664942080000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (12385522111172995506503680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (3170693660460286849664942080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-23356940077857023547414687606444572766633 : Int) * 519486449329813397449104110387200 + (-370610619471887577167451739527201 : Int) * 12385522111172995506503680000000000000000) * (3170693660460286849664942080000000000000000 : Int) = (-8241404366668993103623094960887512044273673 : Int) * 12385522111172995506503680000000000000000 * 519486449329813397449104110387200 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)))) = N3.frac (-8241404366668993103623094960887512044273673) (3170693660460286849664942080000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (3170693660460286849664942080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (3170693660460286849664942080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-8241404369797781838573614041864076356192317 : Int) * 1 + (0 : Int) * 3170693660460286849664942080000000000000000) * (3170693660460286849664942080000000000000000 : Int) = (-8241404369797781838573614041864076356192317 : Int) * 3170693660460286849664942080000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)))) + (0 : Rat)) = N3.frac (-8241404369797781838573614041864076356192317) (3170693660460286849664942080000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (3170693660460286849664942080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (3170693660460286849664942080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-8241404366668993103623094960887512044273673 : Int) * 1 + (0 : Int) * 3170693660460286849664942080000000000000000) * (3170693660460286849664942080000000000000000 : Int) = (-8241404366668993103623094960887512044273673 : Int) * 3170693660460286849664942080000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)))) + (0 : Rat)) = N3.frac (-8241404366668993103623094960887512044273673) (3170693660460286849664942080000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (519486449329813397449104110387200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (3170693660460286849664942080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (99084176889383964052029440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-362379343389321271416212178133377 : Int) * 3170693660460286849664942080000000000000000 - (-8241404366668993103623094960887512044273673 : Int) * 519486449329813397449104110387200) * (99084176889383964052029440000000000000000 : Int) = (188425511941094695793418064166723818461189 : Int) * 519486449329813397449104110387200 * 3170693660460286849664942080000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.lo)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)))) + (0 : Rat))) = N3.frac (188425511941094695793418064166723818461189) (99084176889383964052029440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (20779457973192535897964164415488 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (3170693660460286849664942080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (792673415115071712416235520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-14495173735376925877315293859137 : Int) * 3170693660460286849664942080000000000000000 - (-8241404369797781838573614041864076356192317 : Int) * 20779457973192535897964164415488) * (792673415115071712416235520000000000000000 : Int) = (1507404096318428694914273953461586410825423 : Int) * 20779457973192535897964164415488 * 3170693660460286849664942080000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.hi)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)))) + (0 : Rat))) = N3.frac (1507404096318428694914273953461586410825423) (792673415115071712416235520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (32467903083113337340569006899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-458779030328671440779121685730146338163643 : Int) * (16233951541556668670284503449600000000000000 : Int) = (-458779030328671440779121685730146338163643 : Int) * 1 * 32467903083113337340569006899200000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo)))))) = N3.frac (-458779030328671440779121685730146338163643) (16233951541556668670284503449600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (6493580616622667468113801379840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (3246790308311333734056900689920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-91755805641181643298769941487946133739807 : Int) * (3246790308311333734056900689920000000000000 : Int) = (-91755805641181643298769941487946133739807 : Int) * 1 * 6493580616622667468113801379840000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi)))))) = N3.frac (-91755805641181643298769941487946133739807) (3246790308311333734056900689920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (99084176889383964052029440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (3246790308311333734056900689920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (405848788538916716757112586240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((188425511941094695793418064166723818461189 : Int) * 3246790308311333734056900689920000000000000 - (-91755805641181643298769941487946133739807 : Int) * 99084176889383964052029440000000000000000) * (405848788538916716757112586240000000000000000 : Int) = (783260372615871579382186633512894027134506019 : Int) * 99084176889383964052029440000000000000000 * 3246790308311333734056900689920000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.lo)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))))))) = N3.frac (783260372615871579382186633512894027134506019) (405848788538916716757112586240000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (792673415115071712416235520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (16233951541556668670284503449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (405848788538916716757112586240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((1507404096318428694914273953461586410825423 : Int) * 16233951541556668670284503449600000000000000 - (-458779030328671440779121685730146338163643 : Int) * 792673415115071712416235520000000000000000) * (405848788538916716757112586240000000000000000 : Int) = (783260373073252277815586306315585900796707651 : Int) * 792673415115071712416235520000000000000000 * 16233951541556668670284503449600000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.hi)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))))))) = N3.frac (783260373073252277815586306315585900796707651) (405848788538916716757112586240000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (405848788538916716757112586240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((783260372615871579382186633512894027134506019 : Int) * 259743224664906698724552055193600000000000000 - (-207501313752074996529148190708188378742509041 : Int) * 405848788538916716757112586240000000000000000) * (6493580616622667468113801379840000000000000000 : Int) = (17719698805655820183343690903911013902714822329 : Int) * 405848788538916716757112586240000000000000000 * 259743224664906698724552055193600000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.lo)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)))))) = N3.frac (17719698805655820183343690903911013902714822329) (6493580616622667468113801379840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (405848788538916716757112586240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (259743224664906698724552055193600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((783260373073252277815586306315585900796707651 : Int) * 259743224664906698724552055193600000000000000 - (-207501313754039363274893153624725438982509041 : Int) * 405848788538916716757112586240000000000000000) * (6493580616622667468113801379840000000000000000 : Int) = (17719698813023020526921709741667510387310048441 : Int) * 405848788538916716757112586240000000000000000 * 259743224664906698724552055193600000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.hi)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)))))) = N3.frac (17719698813023020526921709741667510387310048441) (6493580616622667468113801379840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (25902687503 : Int) * (137438953472 : Int) = (25902687503 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G026082FS48.d.lo) = N3.frac (25902687503) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (51805375423 : Int) * (274877906944 : Int) = (51805375423 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G026082FS48.d.hi) = N3.frac (51805375423) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((17719698805655820183343690903911013902714822329 : Int) * 274877906944 - (51805375423 : Int) * 6493580616622667468113801379840000000000000000) * (6493580616622667468113801379840000000000000000 : Int) = (16495874070435512689916576072881013902714822329 : Int) * 6493580616622667468113801379840000000000000000 * 274877906944 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.lo)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G026082FS48.d.hi)) = N3.frac (16495874070435512689916576072881013902714822329) (6493580616622667468113801379840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((17719698813023020526921709741667510387310048441 : Int) * 137438953472 - (25902687503 : Int) * 6493580616622667468113801379840000000000000000) * (6493580616622667468113801379840000000000000000 : Int) = (16495874087653716146972567182007510387310048441 : Int) * 6493580616622667468113801379840000000000000000 * 137438953472 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.hi)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G026082FS48.d.lo)) = N3.frac (16495874087653716146972567182007510387310048441) (6493580616622667468113801379840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G026082D.lo = N3.frac (16495874070435512689916576072881013902714822329) (6493580616622667468113801379840000000000000000) := by simp only [q11EdgeS005G026082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G026082D.hi = N3.frac (16495874087653716146972567182007510387310048441) (6493580616622667468113801379840000000000000000) := by simp only [q11EdgeS005G026082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (16495874070435512689916576072881013902714822329 : Int) * 6493580616622667468113801379840000000000000000 = (16495874070435512689916576072881013902714822329 : Int) * 6493580616622667468113801379840000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.lo)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G026082FS48.d.hi)) = q11EdgeS005G026082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (6493580616622667468113801379840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (16495874087653716146972567182007510387310048441 : Int) * 6493580616622667468113801379840000000000000000 = (16495874087653716146972567182007510387310048441 : Int) * 6493580616622667468113801379840000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E2.l.hi) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E2.a.hi)))) - (((q11EdgeS005G026082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * q11EdgeS005G026082E0.l.lo) + (q11EdgeS005G026082Yp * q11EdgeS005G026082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 0 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 5 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 6 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 7 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082PE.getD 8 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 0 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 1 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 2 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 4 dflt).l.hi) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G026082Xp * (q11EdgeS005G026082FE.getD 3 dflt).l.lo) + (q11EdgeS005G026082Yp * (q11EdgeS005G026082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G026082FS48.d.lo)) = q11EdgeS005G026082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G026082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S = q11EdgeS005G026082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S q11EdgeS005G026082X q11EdgeS005G026082Y q11EdgeS005G026082PE q11EdgeS005G026082FE q11EdgeS005G026082E0 q11EdgeS005G026082E2 q11LiteralS005G026082FS48 q11EdgeS005G026082W
    q11EdgeS005G026082X_exact q11EdgeS005G026082Y_exact q11EdgeS005G026082PE_exact q11EdgeS005G026082FE_exact q11EdgeS005G026082E0_exact q11EdgeS005G026082E2_exact q11LiteralS005G026082FS48_exact q11EdgeS005G026082WCore_exact
theorem q11EdgeS005G026082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S = (q11EdgeS005G026082W, q11EdgeS005G026082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G026082C q11LiteralS005G026082S q11EdgeS005G026082X q11EdgeS005G026082Y q11EdgeS005G026082Xp q11EdgeS005G026082Yp q11EdgeS005G026082PE q11EdgeS005G026082FE q11EdgeS005G026082E0 q11EdgeS005G026082E2 q11LiteralS005G026082FS48 q11EdgeS005G026082W q11EdgeS005G026082D
    q11EdgeS005G026082X_exact q11EdgeS005G026082Y_exact q11EdgeS005G026082Xp_exact q11EdgeS005G026082Yp_exact q11EdgeS005G026082PE_exact q11EdgeS005G026082FE_exact q11EdgeS005G026082E0_exact q11EdgeS005G026082E2_exact q11LiteralS005G026082FS48_exact q11EdgeS005G026082WCore_exact q11EdgeS005G026082DCore_exact
def q11EdgeS005G026082TAtanMagnitude : Rat := ((1453392881 : Rat) / 500000000)
def q11EdgeS005G026082TAtanReduced : Rat := ((500000000 : Rat) / 1453392881)
def q11EdgeS005G026082TAtanRatio : Rat := ((546607119 : Rat) / 6313571524)
def q11EdgeS005G026082TAtanDown : Rat := ((95191902219 : Rat) / 1099511627776)
def q11EdgeS005G026082TAtanUp : Rat := ((23797975555 : Rat) / 274877906944)
def q11EdgeS005G026082TAtanIndex : Nat := 1
theorem q11EdgeS005G026082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G026082T = q11EdgeS005G026082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G026082T = N3.frac (1453392881) (500000000) := by simp only [q11LiteralS005G026082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 500000000 ≤ (1453392881 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G026082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082TAtanMagnitude = N3.frac (1453392881) (500000000) := by simp only [q11EdgeS005G026082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1453392881 : Int) * 500000000 = (1453392881 : Int) * 500000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G026082T = q11EdgeS005G026082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G026082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082TAtanMagnitude = q11EdgeS005G026082TAtanReduced := by
  have hBridge1 : q11EdgeS005G026082TAtanMagnitude = N3.frac (1453392881) (500000000) := by simp only [q11EdgeS005G026082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G026082TAtanReduced = N3.frac (500000000) (1453392881) := by simp only [q11EdgeS005G026082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (500000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 500000000 < (1453392881 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G026082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 500000000 * (1453392881 : Int) = (500000000 : Int) * 1 * (1453392881 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G026082TAtanMagnitude) = N3.frac (500000000) (1453392881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G026082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G026082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G026082TAtanMagnitude) = N3.frac (500000000) (1453392881) := hBridge14.trans hBridge13
  have hInt16 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500000000 : Int) * 1453392881 = (500000000 : Int) * 1453392881 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G026082TAtanMagnitude) = q11EdgeS005G026082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G026082TAtanIndex_exact : atIdx q11EdgeS005G026082TAtanReduced = q11EdgeS005G026082TAtanIndex := by
  have hBridge1 : q11EdgeS005G026082TAtanReduced = N3.frac (500000000) (1453392881) := by simp only [q11EdgeS005G026082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (1453392881 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 1453392881 ≤ (500000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (1453392881 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (500000000 : Int) * 8 < (3 : Int) * 1453392881 := by decide +kernel
  have hBridge33 : q11EdgeS005G026082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G026082TAtanIndex]
theorem q11EdgeS005G026082TAtanRatio_exact : (q11EdgeS005G026082TAtanReduced - (q11EdgeS005G026082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082TAtanReduced * ((q11EdgeS005G026082TAtanIndex : Rat) / 4)) = q11EdgeS005G026082TAtanRatio := by
  have hBridge1 : q11EdgeS005G026082TAtanReduced = N3.frac (500000000) (1453392881) := by simp only [q11EdgeS005G026082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G026082TAtanRatio = N3.frac (546607119) (6313571524) := by simp only [q11EdgeS005G026082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G026082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G026082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G026082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5813571524 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((500000000 : Int) * 4 - (1 : Int) * 1453392881) * (5813571524 : Int) = (546607119 : Int) * 1453392881 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G026082TAtanReduced - ((q11EdgeS005G026082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (546607119) (5813571524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (500000000 : Int) * (1 : Int) * (1453392881 : Int) = (125000000 : Int) * 1453392881 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G026082TAtanReduced * ((q11EdgeS005G026082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (125000000) (1453392881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1453392881 + (125000000 : Int) * 1) * (1453392881 : Int) = (1578392881 : Int) * 1 * 1453392881 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G026082TAtanReduced * ((q11EdgeS005G026082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1578392881) (1453392881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5813571524 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1453392881 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6313571524 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1578392881 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (546607119 : Int) * 1453392881 * (6313571524 : Int) = (546607119 : Int) * 5813571524 * (1578392881 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G026082TAtanReduced - ((q11EdgeS005G026082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082TAtanReduced * ((q11EdgeS005G026082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (546607119) (6313571524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (6313571524 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6313571524 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (546607119 : Int) * 6313571524 = (546607119 : Int) * 6313571524 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082TAtanReduced - ((q11EdgeS005G026082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082TAtanReduced * ((q11EdgeS005G026082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082TAtanDown_exact : rdn q11EdgeS005G026082TAtanRatio = q11EdgeS005G026082TAtanDown := by
  have hBridge1 : q11EdgeS005G026082TAtanRatio = N3.frac (546607119) (6313571524) := by simp only [q11EdgeS005G026082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (6313571524 : Nat) := by decide +kernel
  have hInt3 : (95191902219 : Int) * 6313571524 ≤ (546607119 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (546607119 : Int) * 1099511627776 < ((95191902219 : Int)+1) * 6313571524 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G026082TAtanRatio * (1099511627776 : Rat)⌋ = (95191902219 : Int) := N3.floor_mul (95191902219 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G026082TAtanRatio) = N3.frac (95191902219) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (95191902219 : Int) * 1099511627776 = (95191902219 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G026082TAtanRatio) = q11EdgeS005G026082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G026082TAtanUp_exact : rup q11EdgeS005G026082TAtanRatio = q11EdgeS005G026082TAtanUp := by
  have hBridge1 : q11EdgeS005G026082TAtanRatio = N3.frac (546607119) (6313571524) := by simp only [q11EdgeS005G026082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G026082TAtanRatio) = N3.frac (-546607119) (6313571524) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (546607119) (6313571524))
  have hInt3 : 0 < (6313571524 : Nat) := by decide +kernel
  have hInt4 : (-95191902220 : Int) * 6313571524 ≤ (-546607119 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-546607119 : Int) * 1099511627776 < ((-95191902220 : Int)+1) * 6313571524 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G026082TAtanRatio) * (1099511627776 : Rat)⌋ = (-95191902220 : Int) := N3.floor_mul (-95191902220 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G026082TAtanRatio) = N3.frac (95191902220) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082TAtanUp = N3.frac (23797975555) (274877906944) := by simp only [q11EdgeS005G026082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (95191902220 : Int) * 274877906944 = (23797975555 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G026082TAtanRatio) = q11EdgeS005G026082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G026082TAtanH0 : Rat := ((991693391717346772940261827890080446635026352496780867507322384087602120489974938366221221029570966515462986593350738985557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G026082TAtanH1 : Rat := ((818676319880963490891303928176454632336962162058974821828556624783148684969537815499003078446791369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G026082TAtanH2 : Rat := ((135323057617973149680986057495295845197597239023947670004417100815205003877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G026082TAtanH3 : Rat := ((15983369419434601329933086199250840886570923634775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G026082TAtanH4 : Rat := ((13216630531528276007652287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G026082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082TAtanP1 : Rat := ((9061498248071657123961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082TAtanP2 : Rat := ((82110750499805711310463775384070362120329521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082TAtanP3 : Rat := ((744046421801838397607256605272008795971187910047381819284464752681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082TAtanP4 : Rat := ((6742175347641343869777075947793768060490621085789521721887919726444599393992397624089441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082TAtanP5 : Rat := ((61094210100843953303003247898141412118081290591687467761267628027122601508510230664580130932040346953488195801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082TAtanP6 : Rat := ((553605077796119221563053297439868687492462315687807811091686505540426495626603574383608855291462732838560249347742008995862496687761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082TAtanH6_exact : hsum (-q11EdgeS005G026082TAtanDown ^ 2) 6 0 = q11EdgeS005G026082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G026082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G026082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G026082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G026082TAtanH5_exact : hsum (-q11EdgeS005G026082TAtanDown ^ 2) 5 1 = q11EdgeS005G026082TAtanH5 := by
  have hBridge1 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (-9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-9061498248071657123961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH6)) = q11EdgeS005G026082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G026082TAtanDown ^ 2) 5 0 q11EdgeS005G026082TAtanH6 q11EdgeS005G026082TAtanH5
    q11EdgeS005G026082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_3a5544e90525ac9a : q11EdgeS005G026082TAtanH4 = N3.frac (13216630531528276007652287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanH4_exact : hsum (-q11EdgeS005G026082TAtanDown ^ 2) 4 2 = q11EdgeS005G026082TAtanH4 := by
  have hBridge1 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (-9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-9061498248071657123961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9061498248071657123961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH5) = N3.frac (-9061498248071657123961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9061498248071657123961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13216630531528276007652287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH5)) = N3.frac (13216630531528276007652287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082TAtanH4 = N3.frac (13216630531528276007652287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a5544e90525ac9a
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13216630531528276007652287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13216630531528276007652287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH5)) = q11EdgeS005G026082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G026082TAtanDown ^ 2) 4 1 q11EdgeS005G026082TAtanH5 q11EdgeS005G026082TAtanH4
    q11EdgeS005G026082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_a216213dbf974554 : q11EdgeS005G026082TAtanH3 = N3.frac (15983369419434601329933086199250840886570923634775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanH3_exact : hsum (-q11EdgeS005G026082TAtanDown ^ 2) 3 3 = q11EdgeS005G026082TAtanH3 := by
  have hBridge1 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (-9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082TAtanH4 = N3.frac (13216630531528276007652287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a5544e90525ac9a
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-9061498248071657123961 : Int) * (13216630531528276007652287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13306941600761538615349565804038904234904905423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH4) = N3.frac (-13306941600761538615349565804038904234904905423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13306941600761538615349565804038904234904905423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15983369419434601329933086199250840886570923634775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH4)) = N3.frac (15983369419434601329933086199250840886570923634775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082TAtanH3 = N3.frac (15983369419434601329933086199250840886570923634775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a216213dbf974554
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (15983369419434601329933086199250840886570923634775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15983369419434601329933086199250840886570923634775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH4)) = q11EdgeS005G026082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G026082TAtanDown ^ 2) 3 2 q11EdgeS005G026082TAtanH4 q11EdgeS005G026082TAtanH3
    q11EdgeS005G026082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5e7300ec493a2bcf : q11EdgeS005G026082TAtanH2 = N3.frac (135323057617973149680986057495295845197597239023947670004417100815205003877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanH2_exact : hsum (-q11EdgeS005G026082TAtanDown ^ 2) 2 4 = q11EdgeS005G026082TAtanH2 := by
  have hBridge1 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (-9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082TAtanH3 = N3.frac (15983369419434601329933086199250840886570923634775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a216213dbf974554
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-9061498248071657123961 : Int) * (15983369419434601329933086199250840886570923634775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-144833273992488739385570012381776104223804207094997954189315336865343775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH3) = N3.frac (-144833273992488739385570012381776104223804207094997954189315336865343775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-144833273992488739385570012381776104223804207094997954189315336865343775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135323057617973149680986057495295845197597239023947670004417100815205003877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH3)) = N3.frac (135323057617973149680986057495295845197597239023947670004417100815205003877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082TAtanH2 = N3.frac (135323057617973149680986057495295845197597239023947670004417100815205003877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5e7300ec493a2bcf
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (135323057617973149680986057495295845197597239023947670004417100815205003877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135323057617973149680986057495295845197597239023947670004417100815205003877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH3)) = q11EdgeS005G026082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G026082TAtanDown ^ 2) 2 3 q11EdgeS005G026082TAtanH3 q11EdgeS005G026082TAtanH2
    q11EdgeS005G026082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5410cec95302aec5 : q11EdgeS005G026082TAtanH1 = N3.frac (818676319880963490891303928176454632336962162058974821828556624783148684969537815499003078446791369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanH1_exact : hsum (-q11EdgeS005G026082TAtanDown ^ 2) 1 5 = q11EdgeS005G026082TAtanH1 := by
  have hBridge1 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (-9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082TAtanH2 = N3.frac (135323057617973149680986057495295845197597239023947670004417100815205003877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5e7300ec493a2bcf
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-9061498248071657123961 : Int) * (135323057617973149680986057495295845197597239023947670004417100815205003877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1226229649528963610259809566274310595026359682778831533684798076135303152002932086612441674596797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH2) = N3.frac (-1226229649528963610259809566274310595026359682778831533684798076135303152002932086612441674596797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1226229649528963610259809566274310595026359682778831533684798076135303152002932086612441674596797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818676319880963490891303928176454632336962162058974821828556624783148684969537815499003078446791369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH2)) = N3.frac (818676319880963490891303928176454632336962162058974821828556624783148684969537815499003078446791369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082TAtanH1 = N3.frac (818676319880963490891303928176454632336962162058974821828556624783148684969537815499003078446791369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5410cec95302aec5
  have hInt23 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (818676319880963490891303928176454632336962162058974821828556624783148684969537815499003078446791369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818676319880963490891303928176454632336962162058974821828556624783148684969537815499003078446791369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH2)) = q11EdgeS005G026082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G026082TAtanDown ^ 2) 1 4 q11EdgeS005G026082TAtanH2 q11EdgeS005G026082TAtanH1
    q11EdgeS005G026082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_14810693bb610b0a : q11EdgeS005G026082TAtanH0 = N3.frac (991693391717346772940261827890080446635026352496780867507322384087602120489974938366221221029570966515462986593350738985557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanH0_exact : hsum (-q11EdgeS005G026082TAtanDown ^ 2) 0 6 = q11EdgeS005G026082TAtanH0 := by
  have hBridge1 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (-9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082TAtanH1 = N3.frac (818676319880963490891303928176454632336962162058974821828556624783148684969537815499003078446791369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5410cec95302aec5
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-9061498248071657123961 : Int) * (818676319880963490891303928176454632336962162058974821828556624783148684969537815499003078446791369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2472811346113034077267053331079124981910377742470184932481468180547213986508921566192239983282098587359734616157045964203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH1) = N3.frac (-2472811346113034077267053331079124981910377742470184932481468180547213986508921566192239983282098587359734616157045964203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2472811346113034077267053331079124981910377742470184932481468180547213986508921566192239983282098587359734616157045964203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991693391717346772940261827890080446635026352496780867507322384087602120489974938366221221029570966515462986593350738985557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH1)) = N3.frac (991693391717346772940261827890080446635026352496780867507322384087602120489974938366221221029570966515462986593350738985557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082TAtanH0 = N3.frac (991693391717346772940261827890080446635026352496780867507322384087602120489974938366221221029570966515462986593350738985557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14810693bb610b0a
  have hInt23 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (991693391717346772940261827890080446635026352496780867507322384087602120489974938366221221029570966515462986593350738985557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991693391717346772940261827890080446635026352496780867507322384087602120489974938366221221029570966515462986593350738985557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G026082TAtanDown ^ 2)) * q11EdgeS005G026082TAtanH1)) = q11EdgeS005G026082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G026082TAtanDown ^ 2) 0 5 q11EdgeS005G026082TAtanH1 q11EdgeS005G026082TAtanH0
    q11EdgeS005G026082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G026082TAtanP0_exact : (q11EdgeS005G026082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G026082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_fd087a6c7755453c : q11EdgeS005G026082TAtanP1 = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanP1_exact : (q11EdgeS005G026082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082TAtanP1 := by
  have hBridge1 : q11EdgeS005G026082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge9 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (9061498248071657123961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G026082TAtanP0 * (q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G026082TAtanP1 = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd087a6c7755453c
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9061498248071657123961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9061498248071657123961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082TAtanP0 * (q11EdgeS005G026082TAtanDown ^ 2)) = q11EdgeS005G026082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082TAtanDown ^ 2) 0 q11EdgeS005G026082TAtanP0 q11EdgeS005G026082TAtanP1 q11EdgeS005G026082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_41bf9732012b8da1 : q11EdgeS005G026082TAtanP2 = N3.frac (82110750499805711310463775384070362120329521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanP2_exact : (q11EdgeS005G026082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082TAtanP2 := by
  have hBridge1 : q11EdgeS005G026082TAtanP1 = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd087a6c7755453c
  have hBridge2 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge9 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (9061498248071657123961 : Int) * (9061498248071657123961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (82110750499805711310463775384070362120329521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G026082TAtanP1 * (q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (82110750499805711310463775384070362120329521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G026082TAtanP2 = N3.frac (82110750499805711310463775384070362120329521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41bf9732012b8da1
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82110750499805711310463775384070362120329521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (82110750499805711310463775384070362120329521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082TAtanP1 * (q11EdgeS005G026082TAtanDown ^ 2)) = q11EdgeS005G026082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082TAtanDown ^ 2) 1 q11EdgeS005G026082TAtanP1 q11EdgeS005G026082TAtanP2 q11EdgeS005G026082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_639dc6d4925793df : q11EdgeS005G026082TAtanP3 = N3.frac (744046421801838397607256605272008795971187910047381819284464752681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanP3_exact : (q11EdgeS005G026082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082TAtanP3 := by
  have hBridge1 : q11EdgeS005G026082TAtanP2 = N3.frac (82110750499805711310463775384070362120329521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41bf9732012b8da1
  have hBridge2 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge9 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (82110750499805711310463775384070362120329521 : Int) * (9061498248071657123961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (744046421801838397607256605272008795971187910047381819284464752681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G026082TAtanP2 * (q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (744046421801838397607256605272008795971187910047381819284464752681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G026082TAtanP3 = N3.frac (744046421801838397607256605272008795971187910047381819284464752681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_639dc6d4925793df
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (744046421801838397607256605272008795971187910047381819284464752681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (744046421801838397607256605272008795971187910047381819284464752681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082TAtanP2 * (q11EdgeS005G026082TAtanDown ^ 2)) = q11EdgeS005G026082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082TAtanDown ^ 2) 2 q11EdgeS005G026082TAtanP2 q11EdgeS005G026082TAtanP3 q11EdgeS005G026082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_bfc33e0d0c039715 : q11EdgeS005G026082TAtanP4 = N3.frac (6742175347641343869777075947793768060490621085789521721887919726444599393992397624089441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanP4_exact : (q11EdgeS005G026082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082TAtanP4 := by
  have hBridge1 : q11EdgeS005G026082TAtanP3 = N3.frac (744046421801838397607256605272008795971187910047381819284464752681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_639dc6d4925793df
  have hBridge2 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge9 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (744046421801838397607256605272008795971187910047381819284464752681 : Int) * (9061498248071657123961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6742175347641343869777075947793768060490621085789521721887919726444599393992397624089441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G026082TAtanP3 * (q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (6742175347641343869777075947793768060490621085789521721887919726444599393992397624089441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G026082TAtanP4 = N3.frac (6742175347641343869777075947793768060490621085789521721887919726444599393992397624089441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bfc33e0d0c039715
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6742175347641343869777075947793768060490621085789521721887919726444599393992397624089441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6742175347641343869777075947793768060490621085789521721887919726444599393992397624089441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082TAtanP3 * (q11EdgeS005G026082TAtanDown ^ 2)) = q11EdgeS005G026082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082TAtanDown ^ 2) 3 q11EdgeS005G026082TAtanP3 q11EdgeS005G026082TAtanP4 q11EdgeS005G026082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_8436c6aca2efee25 : q11EdgeS005G026082TAtanP5 = N3.frac (61094210100843953303003247898141412118081290591687467761267628027122601508510230664580130932040346953488195801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanP5_exact : (q11EdgeS005G026082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082TAtanP5 := by
  have hBridge1 : q11EdgeS005G026082TAtanP4 = N3.frac (6742175347641343869777075947793768060490621085789521721887919726444599393992397624089441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bfc33e0d0c039715
  have hBridge2 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge9 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (6742175347641343869777075947793768060490621085789521721887919726444599393992397624089441 : Int) * (9061498248071657123961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (61094210100843953303003247898141412118081290591687467761267628027122601508510230664580130932040346953488195801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G026082TAtanP4 * (q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (61094210100843953303003247898141412118081290591687467761267628027122601508510230664580130932040346953488195801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G026082TAtanP5 = N3.frac (61094210100843953303003247898141412118081290591687467761267628027122601508510230664580130932040346953488195801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8436c6aca2efee25
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61094210100843953303003247898141412118081290591687467761267628027122601508510230664580130932040346953488195801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (61094210100843953303003247898141412118081290591687467761267628027122601508510230664580130932040346953488195801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082TAtanP4 * (q11EdgeS005G026082TAtanDown ^ 2)) = q11EdgeS005G026082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082TAtanDown ^ 2) 4 q11EdgeS005G026082TAtanP4 q11EdgeS005G026082TAtanP5 q11EdgeS005G026082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_62cf822b5599506e : q11EdgeS005G026082TAtanP6 = N3.frac (553605077796119221563053297439868687492462315687807811091686505540426495626603574383608855291462732838560249347742008995862496687761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanP6_exact : (q11EdgeS005G026082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082TAtanP6 := by
  have hBridge1 : q11EdgeS005G026082TAtanP5 = N3.frac (61094210100843953303003247898141412118081290591687467761267628027122601508510230664580130932040346953488195801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8436c6aca2efee25
  have hBridge2 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (95191902219 : Int) * (95191902219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9061498248071657123961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G026082TAtanDown ^ 2) = (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanDown) := pow_two q11EdgeS005G026082TAtanDown
  have hBridge9 : (q11EdgeS005G026082TAtanDown ^ 2) = N3.frac (9061498248071657123961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (61094210100843953303003247898141412118081290591687467761267628027122601508510230664580130932040346953488195801 : Int) * (9061498248071657123961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (553605077796119221563053297439868687492462315687807811091686505540426495626603574383608855291462732838560249347742008995862496687761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G026082TAtanP5 * (q11EdgeS005G026082TAtanDown ^ 2)) = N3.frac (553605077796119221563053297439868687492462315687807811091686505540426495626603574383608855291462732838560249347742008995862496687761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G026082TAtanP6 = N3.frac (553605077796119221563053297439868687492462315687807811091686505540426495626603574383608855291462732838560249347742008995862496687761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62cf822b5599506e
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (553605077796119221563053297439868687492462315687807811091686505540426495626603574383608855291462732838560249347742008995862496687761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (553605077796119221563053297439868687492462315687807811091686505540426495626603574383608855291462732838560249347742008995862496687761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082TAtanP5 * (q11EdgeS005G026082TAtanDown ^ 2)) = q11EdgeS005G026082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082TAtanDown ^ 2) 5 q11EdgeS005G026082TAtanP5 q11EdgeS005G026082TAtanP6 q11EdgeS005G026082TAtanP5_exact hBridge19
def q11EdgeS005G026082TAtanSeries : QI := ⟨((1483612316655850666724365536938341299777297748189594969753556523042382218805428172070138093597218902620614393717531678575540880167838922005146463707792252184389 : Rat) / (5005 * 2 ^ 520)), ((1483612316671515596233430880809502850268103941307278329860206665657812905657372146305087918774433640964706091562918197441431381212634194149514709904244486592699 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G026082TAtanShifted : QI := ⟨((542844679124588349026985965234338787984570012473549776953859372351328812884443970332140227653237179875514324107976107323107521813637248679123448970218534015222981153108177461 : Rat) / (477313995361328125 * 2 ^ 520)), ((542844679126082273124373627755712083970201059399770263896063243724757913915362402934848421318753080190318888474020828822889308644854979567379907419238043923001905428658736587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G026082TAtanPositive : QI := ⟨((2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G026082TAtanValue : QI := ⟨((681398404097 : Rat) / 549755813888), ((340699202049 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0fb371ec5de439c3 : q11EdgeS005G026082TAtanSeries.lo = N3.frac (1483612316655850666724365536938341299777297748189594969753556523042382218805428172070138093597218902620614393717531678575540880167838922005146463707792252184389) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_5eeaf5526c535988 : q11EdgeS005G026082TAtanSeries.hi = N3.frac (1483612316671515596233430880809502850268103941307278329860206665657812905657372146305087918774433640964706091562918197441431381212634194149514709904244486592699) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G026082TAtanSeries_exact : atser q11EdgeS005G026082TAtanRatio = q11EdgeS005G026082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G026082TAtanRatio q11EdgeS005G026082TAtanDown q11EdgeS005G026082TAtanUp q11EdgeS005G026082TAtanH0 q11EdgeS005G026082TAtanP6 q11EdgeS005G026082TAtanSeries
    q11EdgeS005G026082TAtanDown_exact q11EdgeS005G026082TAtanUp_exact q11EdgeS005G026082TAtanH0_exact q11EdgeS005G026082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G026082TAtanSeries.lo = N3.frac (1483612316655850666724365536938341299777297748189594969753556523042382218805428172070138093597218902620614393717531678575540880167838922005146463707792252184389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fb371ec5de439c3
      have hBridge3 : q11EdgeS005G026082TAtanSeries.hi = N3.frac (1483612316671515596233430880809502850268103941307278329860206665657812905657372146305087918774433640964706091562918197441431381212634194149514709904244486592699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eeaf5526c535988
      have hBridge4 : q11EdgeS005G026082TAtanDown = N3.frac (95191902219) (1099511627776) := by simp only [q11EdgeS005G026082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G026082TAtanUp = N3.frac (23797975555) (274877906944) := by simp only [q11EdgeS005G026082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G026082TAtanH0 = N3.frac (991693391717346772940261827890080446635026352496780867507322384087602120489974938366221221029570966515462986593350738985557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14810693bb610b0a
      have hBridge7 : q11EdgeS005G026082TAtanP6 = N3.frac (553605077796119221563053297439868687492462315687807811091686505540426495626603574383608855291462732838560249347742008995862496687761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62cf822b5599506e
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (95191902219 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (95191902219 : Int) * (991693391717346772940261827890080446635026352496780867507322384087602120489974938366221221029570966515462986593350738985557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (94401180375586138495844599048770744956125276127361790852027026652576982583858750702717882084769705952061275771307951461084533197250983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanH0) = N3.frac (94401180375586138495844599048770744956125276127361790852027026652576982583858750702717882084769705952061275771307951461084533197250983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (95191902219 : Int) * (553605077796119221563053297439868687492462315687807811091686505540426495626603574383608855291462732838560249347742008995862496687761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (52698720433510068956696565832981503131982341054496110883904245479206080723244478587800387349247441209850747568650515848772761160270556486041659 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanP6) = N3.frac (52698720433510068956696565832981503131982341054496110883904245479206080723244478587800387349247441209850747568650515848772761160270556486041659) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (52698720433510068956696565832981503131982341054496110883904245479206080723244478587800387349247441209850747568650515848772761160270556486041659 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (52698720433510068956696565832981503131982341054496110883904245479206080723244478587800387349247441209850747568650515848772761160270556486041659 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (52698720433510068956696565832981503131982341054496110883904245479206080723244478587800387349247441209850747568650515848772761160270556486041659) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt35 : ((94401180375586138495844599048770744956125276127361790852027026652576982583858750702717882084769705952061275771307951461084533197250983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (52698720433510068956696565832981503131982341054496110883904245479206080723244478587800387349247441209850747568650515848772761160270556486041659 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1483612316655850666724365536938341299777297748189594969753556523042382218805428172070138093597218902620614393717531678575540880167838922005146463707792252184389 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanH0) - ((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1483612316655850666724365536938341299777297748189594969753556523042382218805428172070138093597218902620614393717531678575540880167838922005146463707792252184389) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt40 : ((94401180375586138495844599048770744956125276127361790852027026652576982583858750702717882084769705952061275771307951461084533197250983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (52698720433510068956696565832981503131982341054496110883904245479206080723244478587800387349247441209850747568650515848772761160270556486041659 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1483612316655891244739099339691437956132989143947006596156168485047762825074447160752294991845731508918873314247263263651168741065042477031239872036286504261819 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanH0) + ((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1483612316655891244739099339691437956132989143947006596156168485047762825074447160752294991845731508918873314247263263651168741065042477031239872036286504261819) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((23797975555 : Int) * 1099511627776 - (95191902219 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G026082TAtanUp - q11EdgeS005G026082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt50 : ((1483612316655891244739099339691437956132989143947006596156168485047762825074447160752294991845731508918873314247263263651168741065042477031239872036286504261819 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1483612316671515596233430880809502850268103941307278329860206665657812905657372146305087918774433640964706091562918197441431381212634194149514709904244486592699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanH0) + ((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G026082TAtanUp - q11EdgeS005G026082TAtanDown)) = N3.frac (1483612316671515596233430880809502850268103941307278329860206665657812905657372146305087918774433640964706091562918197441431381212634194149514709904244486592699) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (1483612316655850666724365536938341299777297748189594969753556523042382218805428172070138093597218902620614393717531678575540880167838922005146463707792252184389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1483612316655850666724365536938341299777297748189594969753556523042382218805428172070138093597218902620614393717531678575540880167838922005146463707792252184389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanH0) - ((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G026082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (1483612316671515596233430880809502850268103941307278329860206665657812905657372146305087918774433640964706091562918197441431381212634194149514709904244486592699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1483612316671515596233430880809502850268103941307278329860206665657812905657372146305087918774433640964706091562918197441431381212634194149514709904244486592699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanH0) + ((q11EdgeS005G026082TAtanDown * q11EdgeS005G026082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G026082TAtanUp - q11EdgeS005G026082TAtanDown)) = q11EdgeS005G026082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_227c36b6334f4029 : q11EdgeS005G026082TAtanShifted.lo = N3.frac (542844679124588349026985965234338787984570012473549776953859372351328812884443970332140227653237179875514324107976107323107521813637248679123448970218534015222981153108177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_74bb8cf6aba135f0 : q11EdgeS005G026082TAtanShifted.hi = N3.frac (542844679126082273124373627755712083970201059399770263896063243724757913915362402934848421318753080190318888474020828822889308644854979567379907419238043923001905428658736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G026082TAtanShifted_exact : atanS q11EdgeS005G026082TAtanReduced = q11EdgeS005G026082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G026082TAtanReduced q11EdgeS005G026082TAtanRatio q11EdgeS005G026082TAtanIndex q11EdgeS005G026082TAtanSeries q11EdgeS005G026082TAtanShifted
    q11EdgeS005G026082TAtanIndex_exact q11EdgeS005G026082TAtanRatio_exact q11EdgeS005G026082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G026082TAtanShifted.lo = N3.frac (542844679124588349026985965234338787984570012473549776953859372351328812884443970332140227653237179875514324107976107323107521813637248679123448970218534015222981153108177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_227c36b6334f4029
      have hBridge3 : q11EdgeS005G026082TAtanShifted.hi = N3.frac (542844679126082273124373627755712083970201059399770263896063243724757913915362402934848421318753080190318888474020828822889308644854979567379907419238043923001905428658736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74bb8cf6aba135f0
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (244978663126864154172 : Rat) = N3.frac (244978663126864154172) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (244978663126864154172 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (244978663126864154172 : Int) * 1 * (250000000000000000000 : Int) = (61244665781716038543 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((244978663126864154172 : Rat) / ((10 : Rat)^21)) = N3.frac (61244665781716038543) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (244978663126864154174 : Rat) = N3.frac (244978663126864154174) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (244978663126864154174 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (244978663126864154174 : Int) * 1 * (500000000000000000000 : Int) = (122489331563432077087 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((244978663126864154174 : Rat) / ((10 : Rat)^21)) = N3.frac (122489331563432077087) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G026082TAtanSeries.lo = N3.frac (1483612316655850666724365536938341299777297748189594969753556523042382218805428172070138093597218902620614393717531678575540880167838922005146463707792252184389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fb371ec5de439c3
      have hBridge23 : q11EdgeS005G026082TAtanSeries.hi = N3.frac (1483612316671515596233430880809502850268103941307278329860206665657812905657372146305087918774433640964706091562918197441431381212634194149514709904244486592699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5eeaf5526c535988
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((61244665781716038543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1483612316655850666724365536938341299777297748189594969753556523042382218805428172070138093597218902620614393717531678575540880167838922005146463707792252184389 : Int) * 250000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (542844679124588349026985965234338787984570012473549776953859372351328812884443970332140227653237179875514324107976107323107521813637248679123448970218534015222981153108177461 : Int) * 250000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G026082TAtanSeries.lo) = N3.frac (542844679124588349026985965234338787984570012473549776953859372351328812884443970332140227653237179875514324107976107323107521813637248679123448970218534015222981153108177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt32 : ((122489331563432077087 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1483612316671515596233430880809502850268103941307278329860206665657812905657372146305087918774433640964706091562918197441431381212634194149514709904244486592699 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (542844679126082273124373627755712083970201059399770263896063243724757913915362402934848421318753080190318888474020828822889308644854979567379907419238043923001905428658736587 : Int) * 500000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G026082TAtanSeries.hi) = N3.frac (542844679126082273124373627755712083970201059399770263896063243724757913915362402934848421318753080190318888474020828822889308644854979567379907419238043923001905428658736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (542844679124588349026985965234338787984570012473549776953859372351328812884443970332140227653237179875514324107976107323107521813637248679123448970218534015222981153108177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (542844679124588349026985965234338787984570012473549776953859372351328812884443970332140227653237179875514324107976107323107521813637248679123448970218534015222981153108177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G026082TAtanSeries.lo) = q11EdgeS005G026082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt39 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt40 : (542844679126082273124373627755712083970201059399770263896063243724757913915362402934848421318753080190318888474020828822889308644854979567379907419238043923001905428658736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (542844679126082273124373627755712083970201059399770263896063243724757913915362402934848421318753080190318888474020828822889308644854979567379907419238043923001905428658736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G026082TAtanSeries.hi) = q11EdgeS005G026082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G026082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_b61b092b942c4352 : q11EdgeS005G026082TAtanPositive.lo = N3.frac (2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59dbaa93b306d84a : q11EdgeS005G026082TAtanPositive.hi = N3.frac (2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082TAtanPositive_exact : atanP q11EdgeS005G026082TAtanMagnitude = q11EdgeS005G026082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082TAtanMagnitude q11EdgeS005G026082TAtanReduced q11EdgeS005G026082TAtanShifted q11EdgeS005G026082TAtanPositive q11EdgeS005G026082TAtanReduced_exact q11EdgeS005G026082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G026082TAtanMagnitude = N3.frac (1453392881) (500000000) := by simp only [q11EdgeS005G026082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082TAtanShifted.lo = N3.frac (542844679124588349026985965234338787984570012473549776953859372351328812884443970332140227653237179875514324107976107323107521813637248679123448970218534015222981153108177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_227c36b6334f4029
  have hBridge3 : q11EdgeS005G026082TAtanShifted.hi = N3.frac (542844679126082273124373627755712083970201059399770263896063243724757913915362402934848421318753080190318888474020828822889308644854979567379907419238043923001905428658736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74bb8cf6aba135f0
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 500000000 < (1453392881 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge15 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge9).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hBridge16 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : 0 < (2 : Int) := by decide +kernel
  have hInt19 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge20 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge16, hBridge15] using N3.le hInt17 hInt18 hInt19
  have hInt21 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge22 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt21
  have hBridge23 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge22, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge24 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge22, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge23).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (542844679126082273124373627755712083970201059399770263896063243724757913915362402934848421318753080190318888474020828822889308644854979567379907419238043923001905428658736587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082TAtanShifted.hi) = N3.frac (2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (542844679124588349026985965234338787984570012473549776953859372351328812884443970332140227653237179875514324107976107323107521813637248679123448970218534015222981153108177461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082TAtanShifted.lo) = N3.frac (2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082TAtanPositive.lo = N3.frac (2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b61b092b942c4352
  have hBridge46 : q11EdgeS005G026082TAtanPositive.hi = N3.frac (2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59dbaa93b306d84a
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082TAtanShifted.hi) = q11EdgeS005G026082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082TAtanShifted.lo) = q11EdgeS005G026082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082TAtanValue_exact : atanI q11LiteralS005G026082T = q11EdgeS005G026082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G026082T q11EdgeS005G026082TAtanMagnitude q11EdgeS005G026082TAtanPositive q11EdgeS005G026082TAtanValue q11EdgeS005G026082TAtanMagnitude_exact q11EdgeS005G026082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G026082T = N3.frac (1453392881) (500000000) := by simp only [q11LiteralS005G026082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082TAtanPositive.lo = N3.frac (2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b61b092b942c4352
  have hBridge3 : q11EdgeS005G026082TAtanPositive.hi = N3.frac (2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59dbaa93b306d84a
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 500000000 ≤ (1453392881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G026082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt10 : (1362796808194 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1145948030596946774332031882007549587652259473097305776983660490380500745120209727883993695635737824049392115021028532721942583412645349226787106379824926230328577462766665728 rfl
  have hInt11 : (2030641207369528496872622886451554411244180364370443798091468125905532880994048891799441128425678847752645203303518403889358381961781919922298289467274727648496418986024153653 : Int) * 1099511627776 < ((1362796808194 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 492383968655072231609569561254663788032169870947248150152726839351614219980329886835082985573377206604626670384815282818170653488570289996403821678657761769671422537233334271 rfl
  have hBridge12 : (rdn q11EdgeS005G026082TAtanPositive.lo) = N3.frac (1362796808194) 1099511627776 := root129_rdn_cert (1362796808194 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((1362796808196 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1150202956444253553240810657231473016766894783811816927335669889549583971674803272773275364746259644399760064666982847860186439768065650473045416182501960579257458715938258943 rfl
  have hInt15 : (2030641207371022420978202208969187802259519418512975351912094143999184751660649261050809896916697446141045151075608700542410262720028869888255314100800315752391297901867126219 : Int) * 1099511627776 ≤ (1362796808196 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 488129042807765452700790786030740358917534560232736999800717440182530993425736341945801316462855386254258720738860967679926797133149988750145511875980727420742541284061741056 rfl
  have hBridge16 : (rup q11EdgeS005G026082TAtanPositive.hi) = N3.frac (1362796808196) 1099511627776 := root129_rup_cert (1362796808196 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G026082TAtanValue.lo = N3.frac (681398404097) (549755813888) := by simp only [q11EdgeS005G026082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G026082TAtanValue.hi = N3.frac (340699202049) (274877906944) := by simp only [q11EdgeS005G026082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1362796808194 : Int) * 549755813888 = (681398404097 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G026082TAtanPositive.lo) = q11EdgeS005G026082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1362796808196 : Int) * 274877906944 = (340699202049 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G026082TAtanPositive.hi) = q11EdgeS005G026082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G026082T : QI := ⟨((681398404097 : Rat) / 274877906944), ((340699202049 : Rat) / 137438953472)⟩
theorem q11EdgeS005G026082T_exact : smul 2 (atanI q11LiteralS005G026082T) = q11EdgeS005G026082T := by
  exact q11TFromAtan082_exact q11LiteralS005G026082T q11EdgeS005G026082TAtanValue q11EdgeS005G026082T q11EdgeS005G026082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G026082TAtanValue.lo = N3.frac (681398404097) (549755813888) := by simp only [q11EdgeS005G026082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G026082TAtanValue.hi = N3.frac (340699202049) (274877906944) := by simp only [q11EdgeS005G026082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G026082T.lo = N3.frac (681398404097) (274877906944) := by simp only [q11EdgeS005G026082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G026082T.hi = N3.frac (340699202049) (137438953472) := by simp only [q11EdgeS005G026082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (681398404097 : Int) * (274877906944 : Int) = (681398404097 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G026082TAtanValue.lo) = N3.frac (681398404097) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (681398404097 : Int) * 274877906944 = (681398404097 : Int) * 274877906944 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G026082TAtanValue.lo) = q11EdgeS005G026082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (340699202049 : Int) * (137438953472 : Int) = (340699202049 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G026082TAtanValue.hi) = N3.frac (340699202049) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (340699202049 : Int) * 137438953472 = (340699202049 : Int) * 137438953472 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G026082TAtanValue.hi) = q11EdgeS005G026082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
