/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.Edges08_08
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

def q11EdgeS005G016082PE : List EV := [q11EdgeS005G016082P00, q11EdgeS005G016082P01, q11EdgeS005G016082P02, q11EdgeS005G016082P03, q11EdgeS005G016082P04, q11EdgeS005G016082P05, q11EdgeS005G016082P06, q11EdgeS005G016082P07, q11EdgeS005G016082P08]
def q11EdgeS005G016082FE : List EV := [q11EdgeS005G016082F00, q11EdgeS005G016082F01, q11EdgeS005G016082F02, q11EdgeS005G016082F03, q11EdgeS005G016082F04]
theorem q11EdgeS005G016082PE_exact : q11PEdges q11EdgeS005G016082X q11EdgeS005G016082Y = q11EdgeS005G016082PE := by
  change [edge (q11EdgeS005G016082X - pinnedEdge 0) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X - pinnedEdge 1) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X - pinnedEdge 2) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X - pinnedEdge 3) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X - pinnedEdge 4) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X - pinnedEdge 5) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X - pinnedEdge 6) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X - pinnedEdge 7) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X - pinnedEdge 8) q11EdgeS005G016082Y] = q11EdgeS005G016082PE
  rw [q11EdgeS005G016082P00_exact, q11EdgeS005G016082P01_exact, q11EdgeS005G016082P02_exact, q11EdgeS005G016082P03_exact, q11EdgeS005G016082P04_exact, q11EdgeS005G016082P05_exact, q11EdgeS005G016082P06_exact, q11EdgeS005G016082P07_exact, q11EdgeS005G016082P08_exact]
  rfl
theorem q11EdgeS005G016082FE_exact : q11FEdges q11EdgeS005G016082X q11EdgeS005G016082Y = q11EdgeS005G016082FE := by
  change [edge (q11EdgeS005G016082X + frequencyEdge 0) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X + frequencyEdge 1) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X + frequencyEdge 2) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X + frequencyEdge 3) q11EdgeS005G016082Y, edge (q11EdgeS005G016082X + frequencyEdge 4) q11EdgeS005G016082Y] = q11EdgeS005G016082FE
  rw [q11EdgeS005G016082F00_exact, q11EdgeS005G016082F01_exact, q11EdgeS005G016082F02_exact, q11EdgeS005G016082F03_exact, q11EdgeS005G016082F04_exact]
  rfl
def q11EdgeS005G016082W : QI := ⟨((-38807886806831837350941369156665496525279635903433 : Rat) / 11283376870100352861470720000000000000000000000000), ((-9701971688215572190215782241282511815034622091863 : Rat) / 2820844217525088215367680000000000000000000000000)⟩
def q11EdgeS005G016082D : QI := ⟨((2090109078193733159448917113295016227126385839 : Rat) / 693250674898965679808761036800000000000000000), ((24024242344208474586210127111783114684384813 : Rat) / 7968398562057076779411046400000000000000000)⟩
theorem q11EdgeS005G016082WCore_exact : q11WIcore q11EdgeS005G016082X q11EdgeS005G016082PE q11EdgeS005G016082FE q11EdgeS005G016082E0 q11EdgeS005G016082E2 q11LiteralS005G016082FS48 = q11EdgeS005G016082W := by
  exact q11WICore082_exact q11EdgeS005G016082X q11EdgeS005G016082PE q11EdgeS005G016082FE q11EdgeS005G016082E0 q11EdgeS005G016082E2 q11LiteralS005G016082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G016082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G016082X = (Li2Lean.P0.Q11Data.N3.frac (102576060283644899729) (168135417552297605000)) := by unfold q11EdgeS005G016082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G016082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12821201241) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (12821201243) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G016082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1744401893) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (13955215147) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G016082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5754752639) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2877376321) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G016082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-46900221) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-750403533) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G016082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7487790683) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-935973835) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G016082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-16365853999) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-16365853995) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G016082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-29123674763) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-3640459345) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G016082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5902764525) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-2951382231) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G016082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-35896736281) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-35896736273) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G016082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (58214656941) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (116429313885) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G016082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (945485415125) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (472742708101) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G016082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1039069533145) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2078139070613) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G016082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3531248464861) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (882812116217) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G016082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5237355775827) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5237355775835) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G016082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16322873219) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (16322873229) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G016082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-191599904713) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-47899976175) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G016082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-61543620427) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-246174481625) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G016082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((12821201241 : Int) * (549755813888) - (-35896736273) * (549755813888)) * (274877906944) = (24358968757) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (12821201241) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-35896736273) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (24358968757) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((12821201243 : Int) * (549755813888) - (-35896736281) * (549755813888)) * (137438953472) = (12179484381) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (12821201243) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-35896736281) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (12179484381) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24358968757) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (12179484381) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((16322873219 : Int) * (137438953472) - (-47899976175) * (274877906944)) * (274877906944) = (112122825569) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (16322873219) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-47899976175) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (112122825569) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((16322873229 : Int) * (549755813888) - (-191599904713) * (274877906944)) * (549755813888) = (224245651171) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (16322873229) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-191599904713) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (224245651171) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082E0.g q11EdgeS005G016082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (112122825569) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (224245651171) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((24358968757 : Int) * (274877906944) + (112122825569) * (274877906944)) * (137438953472) = (68240897163) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (24358968757) (274877906944)) + (Li2Lean.P0.Q11Data.N3.frac (112122825569) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (68240897163) (137438953472)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((12179484381 : Int) * (549755813888) + (224245651171) * (137438953472)) * (549755813888) = (272963588695) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (12179484381) (137438953472)) + (Li2Lean.P0.Q11Data.N3.frac (224245651171) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (272963588695) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082E0.g q11EdgeS005G016082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (68240897163) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (272963588695) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (88151381797659006730240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((102576060283644899729 : Int) * (1257187716482548928405104471)) * (88151381797659006730240000000000000000000000000) = (128957362993771811615240771899366517568564588359) * (168135417552297605000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (102576060283644899729) (168135417552297605000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (128957362993771811615240771899366517568564588359) (88151381797659006730240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (11018922724707375841280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((102576060283644899729 : Int) * (157148464642155793327314923)) * (11018922724707375841280000000000000000000000000) = (16119670382616011681680837045266068611140355867) * (168135417552297605000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (102576060283644899729) (168135417552297605000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16119670382616011681680837045266068611140355867) (11018922724707375841280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (168135417552297605000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (168135417552297605000) ≤ (102576060283644899729) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (102576060283644899729) (168135417552297605000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G016082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (128957362993771811615240771899366517568564588359) (88151381797659006730240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (16119670382616011681680837045266068611140355867) (11018922724707375841280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((58214656941 : Int) * (274877906944) - (16322873229) * (274877906944)) * (8589934592) = (1309118241) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (58214656941) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (16322873229) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1309118241) (8589934592)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((116429313885 : Int) * (274877906944) - (16322873219) * (549755813888)) * (549755813888) = (83783567447) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (116429313885) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (16322873219) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (83783567447) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F00.g q11EdgeS005G016082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1309118241) (8589934592)), (Li2Lean.P0.Q11Data.N3.frac (83783567447) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (88151381797659006730240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (88151381797659006730240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((128957362993771811615240771899366517568564588359 : Int) * (8589934592) + (1309118241) * (88151381797659006730240000000000000000000000000)) * (88151381797659006730240000000000000000000000000) = (142391758872425642557996680407667298818564588359) * (88151381797659006730240000000000000000000000000) * (8589934592) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (128957362993771811615240771899366517568564588359) (88151381797659006730240000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1309118241) (8589934592)) = (Li2Lean.P0.Q11Data.N3.frac (142391758872425642557996680407667298818564588359) (88151381797659006730240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (11018922724707375841280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (11018922724707375841280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((16119670382616011681680837045266068611140355867 : Int) * (549755813888) + (83783567447) * (11018922724707375841280000000000000000000000000)) * (11018922724707375841280000000000000000000000000) = (17798969867908736534044192733718789253230199617) * (11018922724707375841280000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (16119670382616011681680837045266068611140355867) (11018922724707375841280000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (83783567447) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (17798969867908736534044192733718789253230199617) (11018922724707375841280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G016082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F00.g q11EdgeS005G016082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (142391758872425642557996680407667298818564588359) (88151381797659006730240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17798969867908736534044192733718789253230199617) (11018922724707375841280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (88151381797659006730240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (88151381797659006730240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((142391758872425642557996680407667298818564588359 : Int) * (2000000000000000000000) + (1693147180559945309417) * (88151381797659006730240000000000000000000000000)) * (88151381797659006730240000000000000000000000000) = (217018390649010457859563255874177859943899628359) * (88151381797659006730240000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (142391758872425642557996680407667298818564588359) (88151381797659006730240000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (217018390649010457859563255874177859943899628359) (88151381797659006730240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (11018922724707375841280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (11018922724707375841280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((17798969867908736534044192733718789253230199617 : Int) * (1000000000000000000000) + (846573590279972654709) * (11018922724707375841280000000000000000000000000)) * (11018922724707375841280000000000000000000000000) = (27127298839981838446745524128394963081817719617) * (11018922724707375841280000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (17798969867908736534044192733718789253230199617) (11018922724707375841280000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (27127298839981838446745524128394963081817719617) (11018922724707375841280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G016082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F00.g q11EdgeS005G016082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (217018390649010457859563255874177859943899628359) (88151381797659006730240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (27127298839981838446745524128394963081817719617) (11018922724707375841280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((12821201241 : Int) * (1099511627776) - (13955215147) * (549755813888)) * (1099511627776) = (11687187335) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (12821201241) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (13955215147) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11687187335) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((12821201243 : Int) * (137438953472) - (1744401893) * (549755813888)) * (549755813888) = (5843593671) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (12821201243) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1744401893) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (5843593671) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11687187335) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5843593671) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (11687187335)) * (20615843020800000000000) = (16362062269) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11687187335) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (16362062269) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (5843593671)) * (17179869184000000000000) = (13635051899) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5843593671) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (13635051899) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16362062269) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (13635051899) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((1744401893 : Int) * (549755813888) - (2877376321) * (137438953472)) * (549755813888) = (4100231251) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (1744401893) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (2877376321) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (4100231251) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((13955215147 : Int) * (1099511627776) - (5754752639) * (1099511627776)) * (274877906944) = (2050115627) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (13955215147) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (5754752639) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2050115627) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4100231251) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2050115627) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (4100231251)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (4100231251) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (2050115627)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (2050115627) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0272 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((5754752639 : Int) * (1099511627776) - (-750403533) * (1099511627776)) * (274877906944) = (1626289043) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (5754752639) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-750403533) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1626289043) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((2877376321 : Int) * (68719476736) - (-46900221) * (549755813888)) * (549755813888) = (3252578089) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (2877376321) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-46900221) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (3252578089) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1626289043) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (3252578089) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (1626289043)) * (4123168604160000000000) = (7006225995333685879) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1626289043) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (7006225995333685879) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (3252578089)) * (8246337208320000000000) = (14012452003591690517) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (3252578089) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (14012452003591690517) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7006225995333685879) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (14012452003591690517) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((-46900221 : Int) * (137438953472) - (-935973835) * (68719476736)) * (137438953472) = (842173393) * (68719476736) * (137438953472) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (-46900221) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-935973835) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (842173393) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((-750403533 : Int) * (1099511627776) - (-7487790683) * (1099511627776)) * (549755813888) = (3368693575) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (-750403533) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-7487790683) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3368693575) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (842173393) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (3368693575) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (842173393)) * (51539607552000000000000) = (174278633070771386897) * (375000000000) * (137438953472) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (842173393) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (174278633070771386897) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (3368693575)) * (8246337208320000000000) = (27884581316156118047) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (3368693575) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (27884581316156118047) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (174278633070771386897) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (27884581316156118047) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((-7487790683 : Int) * (1099511627776) - (-16365853995) * (1099511627776)) * (68719476736) = (554878957) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (-7487790683) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-16365853995) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (554878957) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((-935973835 : Int) * (1099511627776) - (-16365853999) * (137438953472)) * (1099511627776) = (8878063319) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (-935973835) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-16365853999) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (8878063319) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (554878957) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (8878063319) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (554878957)) * (515396075520000000000) = (2894850038056118009) * (7500000000) * (68719476736) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (554878957) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (2894850038056118009) (515396075520000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (8878063319)) * (8246337208320000000000) = (46317600645417475003) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (8878063319) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (46317600645417475003) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2894850038056118009) (515396075520000000000)), (Li2Lean.P0.Q11Data.N3.frac (46317600645417475003) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((-16365853999 : Int) * (137438953472) - (-3640459345) * (1099511627776)) * (1099511627776) = (12757820761) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (-16365853999) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-3640459345) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (12757820761) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((-16365853995 : Int) * (1099511627776) - (-29123674763) * (1099511627776)) * (34359738368) = (398681899) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (-16365853995) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-29123674763) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (398681899) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12757820761) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (398681899) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (12757820761)) * (103079215104000000000000) = (1025916348681810285091) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12757820761) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1025916348681810285091) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (398681899)) * (3221225472000000000000) = (32059885913897287369) * (93750000000) * (34359738368) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (398681899) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (32059885913897287369) (3221225472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1025916348681810285091) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (32059885913897287369) (3221225472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((-29123674763 : Int) * (68719476736) - (-2951382231) * (1099511627776)) * (1099511627776) = (18098440933) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-29123674763) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-2951382231) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (18098440933) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-3640459345 : Int) * (137438953472) - (-5902764525) * (137438953472)) * (34359738368) = (565576295) * (137438953472) * (137438953472) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-3640459345) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-5902764525) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (565576295) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18098440933) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (565576295) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (18098440933)) * (103079215104000000000000) = (1696728837450651559067) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18098440933) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1696728837450651559067) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (644245094400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (565576295)) * (644245094400000000000) = (10604555531136884741) * (93750000000) * (34359738368) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (565576295) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (10604555531136884741) (644245094400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1696728837450651559067) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (10604555531136884741) (644245094400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-5902764525 : Int) * (549755813888) - (-35896736273) * (137438953472)) * (549755813888) = (12285678173) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-5902764525) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-35896736273) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (12285678173) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-2951382231 : Int) * (549755813888) - (-35896736281) * (68719476736)) * (549755813888) = (12285678433) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-2951382231) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-35896736281) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (12285678433) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P07.g q11EdgeS005G016082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12285678173) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (12285678433) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (12285678173)) * (51539607552000000000000) = (1151782328706464321827) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12285678173) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1151782328706464321827) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (12285678433)) * (51539607552000000000000) = (1151782353081464321567) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12285678433) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1151782353081464321567) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P07.g q11EdgeS005G016082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1151782328706464321827) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1151782353081464321567) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((945485415125 : Int) * (549755813888) - (116429313885) * (1099511627776)) * (1099511627776) = (712626787355) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (945485415125) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (116429313885) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (712626787355) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((472742708101 : Int) * (274877906944) - (58214656941) * (549755813888)) * (549755813888) = (356313394219) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (472742708101) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (58214656941) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (356313394219) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (712626787355) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (356313394219) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (712626787355)) * (41231686041600000000000) = (20795752449523742699561) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (712626787355) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20795752449523742699561) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (356313394219)) * (103079215104000000000000) = (51989381202819156487229) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (356313394219) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (51989381202819156487229) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20795752449523742699561) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (51989381202819156487229) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((1039069533145 : Int) * (549755813888) - (472742708101) * (549755813888)) * (137438953472) = (141581706261) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1039069533145) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (472742708101) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (141581706261) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((2078139070613 : Int) * (1099511627776) - (945485415125) * (1099511627776)) * (17179869184) = (17697713367) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (2078139070613) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (945485415125) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17697713367) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F02.g q11EdgeS005G016082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (141581706261) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (17697713367) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (141581706261)) * (13743895347200000000000) = (3077413717919775541547) * (300000000000) * (137438953472) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (141581706261) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (3077413717919775541547) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (17697713367)) * (1717986918400000000000) = (384676716573943218409) * (300000000000) * (17179869184) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (17697713367) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (384676716573943218409) (1717986918400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F02.g q11EdgeS005G016082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3077413717919775541547) (13743895347200000000000)), (Li2Lean.P0.Q11Data.N3.frac (384676716573943218409) (1717986918400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0664 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((3531248464861 : Int) * (1099511627776) - (2078139070613) * (1099511627776)) * (137438953472) = (181638674281) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (3531248464861) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2078139070613) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (181638674281) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((882812116217 : Int) * (549755813888) - (1039069533145) * (274877906944)) * (549755813888) = (726554699289) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (882812116217) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1039069533145) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (726554699289) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F03.g q11EdgeS005G016082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (181638674281) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (726554699289) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (181638674281)) * (68719476736000000000000) = (404905043641550169509) * (500000000000) * (137438953472) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (181638674281) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (404905043641550169509) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (726554699289)) * (274877906944000000000000) = (1619620179392372323221) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (726554699289) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1619620179392372323221) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F03.g q11EdgeS005G016082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (404905043641550169509) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1619620179392372323221) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((5237355775827 : Int) * (274877906944) - (882812116217) * (1099511627776)) * (1099511627776) = (1706107310959) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (5237355775827) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (882812116217) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1706107310959) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((5237355775835 : Int) * (1099511627776) - (3531248464861) * (1099511627776)) * (549755813888) = (853053655487) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (5237355775835) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3531248464861) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (853053655487) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F04.g q11EdgeS005G016082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1706107310959) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (853053655487) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1706107310959)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1706107310959) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (853053655487)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (853053655487) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F04.g q11EdgeS005G016082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (11018922724707375841280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (11018922724707375841280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((68240897163 : Int) * (11018922724707375841280000000000000000000000000) - (27127298839981838446745524128394963081817719617) * (137438953472)) * (11018922724707375841280000000000000000000000000) = (-21656206740484803402468240166622044380645844617) * (137438953472) * (11018922724707375841280000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (68240897163) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (27127298839981838446745524128394963081817719617) (11018922724707375841280000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-21656206740484803402468240166622044380645844617) (11018922724707375841280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (88151381797659006730240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (88151381797659006730240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((272963588695 : Int) * (88151381797659006730240000000000000000000000000) - (217018390649010457859563255874177859943899628359) * (549755813888)) * (88151381797659006730240000000000000000000000000) = (-173249653846139281041236710659524844807180878359) * (549755813888) * (88151381797659006730240000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (272963588695) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (217018390649010457859563255874177859943899628359) (88151381797659006730240000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-173249653846139281041236710659524844807180878359) (88151381797659006730240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082E0.g q11EdgeS005G016082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G016082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F00.g q11EdgeS005G016082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-21656206740484803402468240166622044380645844617) (11018922724707375841280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-173249653846139281041236710659524844807180878359) (88151381797659006730240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (20615843020800000000000) + (16362062269) * (1)) * (20615843020800000000000) = (16362062269) * (1) * (20615843020800000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (16362062269) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16362062269) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (17179869184000000000000) + (13635051899) * (1)) * (17179869184000000000000) = (13635051899) * (1) * (17179869184000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (13635051899) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (13635051899) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16362062269) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (13635051899) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((16362062269 : Int) * (1) + (0) * (20615843020800000000000)) * (20615843020800000000000) = (16362062269) * (20615843020800000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (16362062269) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (16362062269) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((13635051899 : Int) * (1) + (0) * (17179869184000000000000)) * (17179869184000000000000) = (13635051899) * (17179869184000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (13635051899) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (13635051899) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16362062269) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (13635051899) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (429496729600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((16362062269 : Int) * (4123168604160000000000) + (7006225995333685879) * (20615843020800000000000)) * (429496729600000000000) = (729815208188135243) * (20615843020800000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (16362062269) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (7006225995333685879) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (729815208188135243) (429496729600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((13635051899 : Int) * (8246337208320000000000) + (14012452003591690517) * (17179869184000000000000)) * (206158430208000000000000) = (350311300253412885713) * (17179869184000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (13635051899) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14012452003591690517) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (350311300253412885713) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (729815208188135243) (429496729600000000000)), (Li2Lean.P0.Q11Data.N3.frac (350311300253412885713) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (429496729600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((729815208188135243 : Int) * (51539607552000000000000) + (174278633070771386897) * (429496729600000000000)) * (51539607552000000000000) = (261856458053347616057) * (429496729600000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (729815208188135243) (429496729600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (174278633070771386897) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (261856458053347616057) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((350311300253412885713 : Int) * (8246337208320000000000) + (27884581316156118047) * (206158430208000000000000)) * (25769803776000000000000) = (130928229144664479611) * (206158430208000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (350311300253412885713) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (27884581316156118047) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (130928229144664479611) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (261856458053347616057) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (130928229144664479611) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((261856458053347616057 : Int) * (515396075520000000000) + (2894850038056118009) * (51539607552000000000000)) * (51539607552000000000000) = (551341461858959416957) * (51539607552000000000000) * (515396075520000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (261856458053347616057) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2894850038056118009) (515396075520000000000)) = (Li2Lean.P0.Q11Data.N3.frac (551341461858959416957) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((130928229144664479611 : Int) * (8246337208320000000000) + (46317600645417475003) * (25769803776000000000000)) * (206158430208000000000000) = (2205365849292752711963) * (25769803776000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (130928229144664479611) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (46317600645417475003) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2205365849292752711963) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (551341461858959416957) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2205365849292752711963) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((551341461858959416957 : Int) * (103079215104000000000000) + (1025916348681810285091) * (51539607552000000000000)) * (6871947673600000000000) = (141906618159981941267) * (51539607552000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (551341461858959416957) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1025916348681810285091) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (141906618159981941267) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((2205365849292752711963 : Int) * (3221225472000000000000) + (32059885913897287369) * (206158430208000000000000)) * (68719476736000000000000) = (1419066182594059701193) * (206158430208000000000000) * (3221225472000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (2205365849292752711963) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (32059885913897287369) (3221225472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1419066182594059701193) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (141906618159981941267) (6871947673600000000000)), (Li2Lean.P0.Q11Data.N3.frac (1419066182594059701193) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((141906618159981941267 : Int) * (103079215104000000000000) + (1696728837450651559067) * (6871947673600000000000)) * (12884901888000000000000) = (478166013731297584759) * (6871947673600000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (141906618159981941267) (6871947673600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1696728837450651559067) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (478166013731297584759) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (644245094400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((1419066182594059701193 : Int) * (644245094400000000000) + (10604555531136884741) * (68719476736000000000000)) * (206158430208000000000000) = (7650656317745982220699) * (68719476736000000000000) * (644245094400000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (1419066182594059701193) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (10604555531136884741) (644245094400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7650656317745982220699) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (478166013731297584759) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7650656317745982220699) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((478166013731297584759 : Int) * (51539607552000000000000) + (1151782328706464321827) * (12884901888000000000000)) * (51539607552000000000000) = (3064446383631654660863) * (12884901888000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (478166013731297584759) (12884901888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1151782328706464321827) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3064446383631654660863) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((7650656317745982220699 : Int) * (51539607552000000000000) + (1151782353081464321567) * (206158430208000000000000)) * (68719476736000000000000) = (4085928576690613168989) * (206158430208000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (7650656317745982220699) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1151782353081464321567) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4085928576690613168989) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P07.g q11EdgeS005G016082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3064446383631654660863) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4085928576690613168989) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (3064446383631654660863)) * (25769803776000000000000) = (3064446383631654660863) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (3064446383631654660863) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3064446383631654660863) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (4085928576690613168989)) * (34359738368000000000000) = (4085928576690613168989) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (4085928576690613168989) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4085928576690613168989) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P07.g q11EdgeS005G016082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3064446383631654660863) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4085928576690613168989) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (11018922724707375841280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (1410422108762544107683840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-21656206740484803402468240166622044380645844617 : Int) * (34359738368000000000000) - (4085928576690613168989) * (11018922724707375841280000000000000000000000000)) * (1410422108762544107683840000000000000000000000000) = (-2939716461642099096321828653101812347554943501601) * (11018922724707375841280000000000000000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-21656206740484803402468240166622044380645844617) (11018922724707375841280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (4085928576690613168989) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2939716461642099096321828653101812347554943501601) (1410422108762544107683840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (88151381797659006730240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (1057816581571908080762880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-173249653846139281041236710659524844807180878359 : Int) * (25769803776000000000000) - (3064446383631654660863) * (88151381797659006730240000000000000000000000000)) * (1057816581571908080762880000000000000000000000000) = (-2204787343291985979217220448874435377216199837183) * (88151381797659006730240000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-173249653846139281041236710659524844807180878359) (88151381797659006730240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (3064446383631654660863) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2204787343291985979217220448874435377216199837183) (1057816581571908080762880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082E0.g q11EdgeS005G016082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G016082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F00.g q11EdgeS005G016082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P07.g q11EdgeS005G016082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2939716461642099096321828653101812347554943501601) (1410422108762544107683840000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2204787343291985979217220448874435377216199837183) (1057816581571908080762880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (41231686041600000000000) + (20795752449523742699561) * (1)) * (41231686041600000000000) = (20795752449523742699561) * (1) * (41231686041600000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (20795752449523742699561) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20795752449523742699561) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (103079215104000000000000) + (51989381202819156487229) * (1)) * (103079215104000000000000) = (51989381202819156487229) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (51989381202819156487229) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (51989381202819156487229) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20795752449523742699561) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (51989381202819156487229) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((20795752449523742699561 : Int) * (13743895347200000000000) + (3077413717919775541547) * (41231686041600000000000)) * (20615843020800000000000) = (15013996801641534662101) * (41231686041600000000000) * (13743895347200000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (20795752449523742699561) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3077413717919775541547) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15013996801641534662101) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((51989381202819156487229 : Int) * (1717986918400000000000) + (384676716573943218409) * (103079215104000000000000)) * (103079215104000000000000) = (75069984197255749591769) * (103079215104000000000000) * (1717986918400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (51989381202819156487229) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (384676716573943218409) (1717986918400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (75069984197255749591769) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F02.g q11EdgeS005G016082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15013996801641534662101) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (75069984197255749591769) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((15013996801641534662101 : Int) * (68719476736000000000000) + (404905043641550169509) * (20615843020800000000000)) * (206158430208000000000000) = (151354683147339997129537) * (20615843020800000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (15013996801641534662101) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (404905043641550169509) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (151354683147339997129537) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((75069984197255749591769 : Int) * (274877906944000000000000) + (1619620179392372323221) * (103079215104000000000000)) * (164926744166400000000000) = (121083746823244622740763) * (103079215104000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (75069984197255749591769) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1619620179392372323221) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (121083746823244622740763) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F02.g q11EdgeS005G016082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F03.g q11EdgeS005G016082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (151354683147339997129537) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (121083746823244622740763) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((151354683147339997129537 : Int) * (1) + (0) * (206158430208000000000000)) * (206158430208000000000000) = (151354683147339997129537) * (206158430208000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (151354683147339997129537) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (151354683147339997129537) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((121083746823244622740763 : Int) * (1) + (0) * (164926744166400000000000)) * (164926744166400000000000) = (121083746823244622740763) * (164926744166400000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (121083746823244622740763) (164926744166400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (121083746823244622740763) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F02.g q11EdgeS005G016082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F03.g q11EdgeS005G016082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F04.g q11EdgeS005G016082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (151354683147339997129537) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (121083746823244622740763) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (1410422108762544107683840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (33850130610301058584412160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-2939716461642099096321828653101812347554943501601 : Int) * (164926744166400000000000) - (121083746823244622740763) * (1410422108762544107683840000000000000000000000000)) * (33850130610301058584412160000000000000000000000000) = (-95404838549775274933342824896151187714139688960299) * (1410422108762544107683840000000000000000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-2939716461642099096321828653101812347554943501601) (1410422108762544107683840000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (121083746823244622740763) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-95404838549775274933342824896151187714139688960299) (33850130610301058584412160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (1057816581571908080762880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (8462532652575264646103040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-2204787343291985979217220448874435377216199837183 : Int) * (206158430208000000000000) - (151354683147339997129537) * (1057816581571908080762880000000000000000000000000)) * (8462532652575264646103040000000000000000000000000) = (-23851209598258180769763947440428871655152694400589) * (1057816581571908080762880000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-2204787343291985979217220448874435377216199837183) (1057816581571908080762880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (151354683147339997129537) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-23851209598258180769763947440428871655152694400589) (8462532652575264646103040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082E0.g q11EdgeS005G016082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G016082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F00.g q11EdgeS005G016082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P07.g q11EdgeS005G016082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F02.g q11EdgeS005G016082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F03.g q11EdgeS005G016082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F04.g q11EdgeS005G016082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-95404838549775274933342824896151187714139688960299) (33850130610301058584412160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-23851209598258180769763947440428871655152694400589) (8462532652575264646103040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-246174481625) * (51539607552000000000000)) * (51539607552000000000000) = (16001442396597333314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-246174481625) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (16001442396597333314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (274877906944) - (-61543620427) * (103079215104000000000000)) * (103079215104000000000000) = (32002884801060469454039) * (103079215104000000000000) * (274877906944) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-61543620427) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (32002884801060469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G016082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16001442396597333314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (32002884801060469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (16001442396597333314171)) * (25769803776000000000000) = (16001442396597333314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (16001442396597333314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16001442396597333314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (32002884801060469454039)) * (51539607552000000000000) = (32002884801060469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (32002884801060469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (32002884801060469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G016082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16001442396597333314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (32002884801060469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (33850130610301058584412160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (11283376870100352861470720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-95404838549775274933342824896151187714139688960299 : Int) * (51539607552000000000000) - (32002884801060469454039) * (33850130610301058584412160000000000000000000000000)) * (11283376870100352861470720000000000000000000000000) = (-38807886806831837350941369156665496525279635903433) * (33850130610301058584412160000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-95404838549775274933342824896151187714139688960299) (33850130610301058584412160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (32002884801060469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-38807886806831837350941369156665496525279635903433) (11283376870100352861470720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (8462532652575264646103040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (2820844217525088215367680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-23851209598258180769763947440428871655152694400589 : Int) * (25769803776000000000000) - (16001442396597333314171) * (8462532652575264646103040000000000000000000000000)) * (2820844217525088215367680000000000000000000000000) = (-9701971688215572190215782241282511815034622091863) * (8462532652575264646103040000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-23851209598258180769763947440428871655152694400589) (8462532652575264646103040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (16001442396597333314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9701971688215572190215782241282511815034622091863) (2820844217525088215367680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082E0.g q11EdgeS005G016082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G016082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F00.g q11EdgeS005G016082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P07.g q11EdgeS005G016082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F02.g q11EdgeS005G016082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F03.g q11EdgeS005G016082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F04.g q11EdgeS005G016082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G016082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-38807886806831837350941369156665496525279635903433) (11283376870100352861470720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9701971688215572190215782241282511815034622091863) (2820844217525088215367680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G016082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-38807886806831837350941369156665496525279635903433) (11283376870100352861470720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9701971688215572190215782241282511815034622091863) (2820844217525088215367680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G016082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082E0.g q11EdgeS005G016082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G016082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F00.g q11EdgeS005G016082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P07.g q11EdgeS005G016082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F02.g q11EdgeS005G016082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F03.g q11EdgeS005G016082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F04.g q11EdgeS005G016082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G016082FS48.v))) q11EdgeS005G016082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082E0.g q11EdgeS005G016082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G016082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F00.g q11EdgeS005G016082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P00.g q11EdgeS005G016082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P01.g q11EdgeS005G016082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P02.g q11EdgeS005G016082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P03.g q11EdgeS005G016082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P04.g q11EdgeS005G016082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P05.g q11EdgeS005G016082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P06.g q11EdgeS005G016082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082P07.g q11EdgeS005G016082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F01.g q11EdgeS005G016082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F02.g q11EdgeS005G016082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F03.g q11EdgeS005G016082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G016082F04.g q11EdgeS005G016082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G016082FS48.v))) = q11EdgeS005G016082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G016082DCore_exact : q11DIcore q11EdgeS005G016082Xp q11EdgeS005G016082Yp q11EdgeS005G016082PE q11EdgeS005G016082FE q11EdgeS005G016082E0 q11EdgeS005G016082E2 q11LiteralS005G016082FS48 = q11EdgeS005G016082D := by
  refine q11DICore082_exact q11EdgeS005G016082Xp q11EdgeS005G016082Yp q11EdgeS005G016082PE q11EdgeS005G016082FE q11EdgeS005G016082E0 q11EdgeS005G016082E2 q11LiteralS005G016082FS48 q11EdgeGlobals082L11 q11EdgeS005G016082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G016082Xp = N3.frac (-39297764230740000) (33627083510459521) := by simp only [q11EdgeS005G016082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G016082Yp = N3.frac (-3120602123895230309) (6725416702091904200) := by simp only [q11EdgeS005G016082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G016082FS48.c0 = N3.frac (7310067258713007008348553693766645905514306309321579008687580376775554297399815218035775069989561642408180118768843411910453323462768549120659240044694045191259892214265199634575515410342973880738771339520776179487335656736704739618796153837117113068942545840776060951306395539078331440526677261842517066454080423557183046732037998170964954549756595524115747809978345668116921462305490317305034302314060319780229081984545938026927674135676770764711520159828054247925796885909446192000926106334964497490281677233495354294436892243929226363231787402350329912883622256414517118497435144468325123276344513866752083859247471446109150837047346326892889254463454440570057673878063701972555507142075813964143048355192672404968360260078978358635012826030802502183153862231498801519015641343938983516161) (19102126483819757458615398121681642926471403323806009255079194086043006613413867719427384089190463978169763957874877130553126961216169259549657227525978389362086479524108612167790355577749200944553603905779585381179748056579030073656681330844492445074309065042931728108468572271783053261039665723180223290149005018690504844862141035803331632863500496414859502590247554140755251619936353206750694346583219679991748675419572913782105331741785559752035841157290770456411761074796781912359849949935891574093548590942757569549359480942846866240800251265948631829998344930954675706420413522688337660772469240131311587030863334121999711395040442089329406974179638656194259787729316094974447751439450434102802165902046182022577096037083774901426334995447084273990853819485909414350088921343938983516161) := by simp only [q11LiteralS005G016082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G016082FS48.c1 = N3.frac (-642155338985485893351253009845913041393785241197869037835850919012112245399172164470889900228777705116652881517900240805164958452588955796644361046566178150891203219129508622651655050890219660890844804447378347056966050516468493237805209522679570928828505714515031889480941890237706534036674757798074063099923444804173374254608392789952114628545792609297319483447341603208044242115077624477299738083322595136302730162911511351805853806399383603468408855068233060196707116032862394409550002308865270385815624647981618185309393474210011641117977553159914946748176605553118587558240766368007694018488022482177012725948875297434394154373310831408321156583018911721047264974377839935658015617201196950300758843349687437934066289898738622976926044759065143258610688163908758967078174178000036396216127567249439818881) (642348802498767476112776700376826154682727939435731309987139612373769555186362984435280448056352011453610360766159163503785794230357558307516203896208664032384142790257160700833886332757521869983717808778354505886494311073288348208361926660242478135908871098601678532209680048625850735410660689113432119591069051493427278197432490525172428665438974379134004710132368468154196287020976524147906667504958097160594276509835351003362363499011343598441121165312127045254438516739259530507033867458713055717193601851893979962979551233792256326263527753370876634179578449402150733465784712231464025064233141857017683940611854715701526173435998975345159227208845861255650554399541628052810008915064875661269888060726335196827334877461502805224362158331612903550941001976723692282629617113950024842267347567249439818881) := by simp only [q11LiteralS005G016082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G016082FS48.s0 = N3.frac (17648063714666838024186439263472568663231431176776970120208363317689348805964717574703664409348206812632604096080387691237683478228270351497808353561500609270672254497992983998185116040719244070017397163266953316682917351952273372522313165485141254688302749747082894810220505318592940383437467832946132362839416367721300229000509783996899373722123661041587366688830653306155166563032946349565939642310790126265641347449734455210435641783488866604566314961043123755869208920942084021125245716311406612127617639681905978676588471842818746667105079899754707811530212680488261309106816869955574664964336157899868205281463979108059995418263118958101283872519514699696306652345897123218981308260872458205904247310399475317067611966069450607683819089742929133418107751242751823451897707217929600000000) (19102126483819757458615398121681642926471403323806009255079194086043006613413867719427384089190463978169763957874877130553126961216169259549657227525978389362086479524108612167790355577749200944553603905779585381179748056579030073656681330844492445074309065042931728108468572271783053261039665723180223290149005018690504844862141035803331632863500496414859502590247554140755251619936353206750694346583219679991748675419572913782105331741785559752035841157290770456411761074796781912359849949935891574093548590942757569549359480942846866240800251265948631829998344930954675706420413522688337660772469240131311587030863334121999711395040442089329406974179638656194259787729316094974447751439450434102802165902046182022577096037083774901426334995447084273990853819485909414350088921343938983516161) := by simp only [q11LiteralS005G016082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G016082FS48.s1 = N3.frac (-15764031338343847455951855245363969388513986893439056049446234395145299565659800642259106358169593635721950677782789273894812786936092171944807405704733491191962977100249213921929939188885749802702980014742287904481414372767894653591437309751873766999050714963590175307422813265613405504114487753335573164011837713196421669810307204360528043943945161649892385248429549149571968119832116665616873789020693362661382905046023110628677986807142040441939448970770705790300493027514454764459386783522426118365540429061274290744218179583738700444149119137918574703562519549936691101545788343915228086686135751351452893894626317100718464284550279129798143252682687065980718836061157845488885999162592566944358984568960523123323070334467918896127361770848376242163776918587399810594072587255052413044790107465800000000) (642348802498767476112776700376826154682727939435731309987139612373769555186362984435280448056352011453610360766159163503785794230357558307516203896208664032384142790257160700833886332757521869983717808778354505886494311073288348208361926660242478135908871098601678532209680048625850735410660689113432119591069051493427278197432490525172428665438974379134004710132368468154196287020976524147906667504958097160594276509835351003362363499011343598441121165312127045254438516739259530507033867458713055717193601851893979962979551233792256326263527753370876634179578449402150733465784712231464025064233141857017683940611854715701526173435998975345159227208845861255650554399541628052810008915064875661269888060726335196827334877461502805224362158331612903550941001976723692282629617113950024842267347567249439818881) := by simp only [q11LiteralS005G016082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G016082FS48.v.lo = N3.frac (-61543620427) (274877906944) := by simp only [q11LiteralS005G016082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G016082FS48.v.hi = N3.frac (-246174481625) (1099511627776) := by simp only [q11LiteralS005G016082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G016082FS48.d.lo = N3.frac (1512778809) (8589934592) := by simp only [q11LiteralS005G016082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G016082FS48.d.hi = N3.frac (96817844213) (549755813888) := by simp only [q11LiteralS005G016082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G016082P00.g.lo = N3.frac (12821201241) (549755813888) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G016082P00.g.hi = N3.frac (12821201243) (549755813888) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G016082P00.l.lo = N3.frac (223481697521) (2199023255552) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G016082P00.l.hi = N3.frac (223481697523) (2199023255552) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G016082P00.a.lo = N3.frac (364281428051) (1099511627776) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G016082P00.a.hi = N3.frac (364281428053) (1099511627776) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G016082PE.getD 0 dflt).g.lo = q11EdgeS005G016082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G016082PE.getD 0 dflt).g.lo = N3.frac (12821201241) (549755813888) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G016082PE.getD 0 dflt).g.hi = q11EdgeS005G016082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G016082PE.getD 0 dflt).g.hi = N3.frac (12821201243) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G016082PE.getD 0 dflt).l.lo = q11EdgeS005G016082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G016082PE.getD 0 dflt).l.lo = N3.frac (223481697521) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G016082PE.getD 0 dflt).l.hi = q11EdgeS005G016082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G016082PE.getD 0 dflt).l.hi = N3.frac (223481697523) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G016082PE.getD 0 dflt).a.lo = q11EdgeS005G016082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G016082PE.getD 0 dflt).a.lo = N3.frac (364281428051) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G016082PE.getD 0 dflt).a.hi = q11EdgeS005G016082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G016082PE.getD 0 dflt).a.hi = N3.frac (364281428053) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-39297764230740000 : Int) * 1 < (0 : Int) * 33627083510459521 := by decide +kernel
  have hBridge38 : q11EdgeS005G016082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-39297764230740000 : Int) * (223481697523 : Int) * (2310835582996552266029203456 : Int) = (-274447845598262670576781875 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) = N3.frac (-274447845598262670576781875) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-39297764230740000 : Int) * (223481697521 : Int) * (2310835582996552266029203456 : Int) = (-274447845595806560312360625 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) = N3.frac (-274447845595806560312360625) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (6725416702091904200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-3120602123895230309 : Int) * 1 < (0 : Int) * 6725416702091904200 := by decide +kernel
  have hBridge52 : q11EdgeS005G016082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-3120602123895230309 : Int) * (364281428053 : Int) * (7394673865588967251293451059200 : Int) = (-1136777398077779331917848458377 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi) = N3.frac (-1136777398077779331917848458377) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-3120602123895230309 : Int) * (364281428051 : Int) * (7394673865588967251293451059200 : Int) = (-1136777398071538127670057997759 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo) = N3.frac (-1136777398071538127670057997759) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-274447845598262670576781875 : Int) * 7394673865588967251293451059200 + (-1136777398077779331917848458377 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (-2015010503992219877763550458377 : Int) * 2310835582996552266029203456 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) = N3.frac (-2015010503992219877763550458377) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-274447845595806560312360625 : Int) * 7394673865588967251293451059200 + (-1136777398071538127670057997759 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (-2015010503978119120669611997759 : Int) * 2310835582996552266029203456 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) = N3.frac (-2015010503978119120669611997759) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G016082P01.g.lo = N3.frac (1744401893) (137438953472) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G016082P01.g.hi = N3.frac (13955215147) (1099511627776) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G016082P01.l.lo = N3.frac (154616400351) (2199023255552) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G016082P01.l.hi = N3.frac (154616400353) (2199023255552) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G016082P01.a.lo = N3.frac (242894603773) (1099511627776) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G016082P01.a.hi = N3.frac (242894603775) (1099511627776) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G016082PE.getD 1 dflt).g.lo = q11EdgeS005G016082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G016082PE.getD 1 dflt).g.lo = N3.frac (1744401893) (137438953472) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G016082PE.getD 1 dflt).g.hi = q11EdgeS005G016082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G016082PE.getD 1 dflt).g.hi = N3.frac (13955215147) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G016082PE.getD 1 dflt).l.lo = q11EdgeS005G016082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G016082PE.getD 1 dflt).l.lo = N3.frac (154616400351) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G016082PE.getD 1 dflt).l.hi = q11EdgeS005G016082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G016082PE.getD 1 dflt).l.hi = N3.frac (154616400353) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G016082PE.getD 1 dflt).a.lo = q11EdgeS005G016082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G016082PE.getD 1 dflt).a.lo = N3.frac (242894603773) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G016082PE.getD 1 dflt).a.hi = q11EdgeS005G016082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G016082PE.getD 1 dflt).a.hi = N3.frac (242894603775) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-39297764230740000 : Int) * (154616400353 : Int) * (2310835582996552266029203456 : Int) = (-189877463977434340920350625 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) = N3.frac (-189877463977434340920350625) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-39297764230740000 : Int) * (154616400351 : Int) * (2310835582996552266029203456 : Int) = (-189877463974978230655929375 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) = N3.frac (-189877463974978230655929375) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (295786954623558690051738042368 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-3120602123895230309 : Int) * (242894603775 : Int) * (295786954623558690051738042368 : Int) = (-30319096656918217020677032659 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi) = N3.frac (-30319096656918217020677032659) (295786954623558690051738042368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-3120602123895230309 : Int) * (242894603773 : Int) * (7394673865588967251293451059200 : Int) = (-757977416416714221269135355857 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo) = N3.frac (-757977416416714221269135355857) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (295786954623558690051738042368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (295786954623558690051738042368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-189877463977434340920350625 : Int) * 295786954623558690051738042368 + (-30319096656918217020677032659 : Int) * 2310835582996552266029203456) * (295786954623558690051738042368 : Int) = (-54623412046029812658481912659 : Int) * 2310835582996552266029203456 * 295786954623558690051738042368 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) = N3.frac (-54623412046029812658481912659) (295786954623558690051738042368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-189877463974978230655929375 : Int) * 7394673865588967251293451059200 + (-757977416416714221269135355857 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (-1365585301136644559368109355857 : Int) * 2310835582996552266029203456 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) = N3.frac (-1365585301136644559368109355857) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G016082P02.g.lo = N3.frac (5754752639) (1099511627776) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G016082P02.g.hi = N3.frac (2877376321) (549755813888) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G016082P02.l.lo = N3.frac (56304368479) (1099511627776) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G016082P02.l.hi = N3.frac (1759511515) (34359738368) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G016082P02.a.lo = N3.frac (57601487223) (549755813888) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G016082P02.a.hi = N3.frac (7200185903) (68719476736) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G016082PE.getD 2 dflt).g.lo = q11EdgeS005G016082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G016082PE.getD 2 dflt).g.lo = N3.frac (5754752639) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G016082PE.getD 2 dflt).g.hi = q11EdgeS005G016082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G016082PE.getD 2 dflt).g.hi = N3.frac (2877376321) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G016082PE.getD 2 dflt).l.lo = q11EdgeS005G016082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G016082PE.getD 2 dflt).l.lo = N3.frac (56304368479) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G016082PE.getD 2 dflt).l.hi = q11EdgeS005G016082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G016082PE.getD 2 dflt).l.hi = N3.frac (1759511515) (34359738368) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G016082PE.getD 2 dflt).a.lo = q11EdgeS005G016082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G016082PE.getD 2 dflt).a.lo = N3.frac (57601487223) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G016082PE.getD 2 dflt).a.hi = q11EdgeS005G016082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G016082PE.getD 2 dflt).a.hi = N3.frac (7200185903) (68719476736) := hBridge137.trans hBridge126
  have hInt139 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (36106805984321129156706304 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-39297764230740000 : Int) * (1759511515 : Int) * (36106805984321129156706304 : Int) = (-2160777146179442092846875 : Int) * 33627083510459521 * 34359738368 := by decide +kernel
  have hBridge143 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) = N3.frac (-2160777146179442092846875) (36106805984321129156706304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-39297764230740000 : Int) * (56304368479 : Int) * (1155417791498276133014601728 : Int) = (-69144868676514091838889375 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) = N3.frac (-69144868676514091838889375) (1155417791498276133014601728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-3120602123895230309 : Int) * (7200185903 : Int) * (462167116599310453205840691200 : Int) = (-22468915421342296719800134027 : Int) * 6725416702091904200 * 68719476736 := by decide +kernel
  have hBridge153 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi) = N3.frac (-22468915421342296719800134027) (462167116599310453205840691200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-3120602123895230309 : Int) * (57601487223 : Int) * (3697336932794483625646725529600 : Int) = (-179751323367617771634505841907 : Int) * 6725416702091904200 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo) = N3.frac (-179751323367617771634505841907) (3697336932794483625646725529600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (36106805984321129156706304 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-2160777146179442092846875 : Int) * 462167116599310453205840691200 + (-22468915421342296719800134027 : Int) * 36106805984321129156706304) * (462167116599310453205840691200 : Int) = (-50126862892439155508240134027 : Int) * 36106805984321129156706304 * 462167116599310453205840691200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) = N3.frac (-50126862892439155508240134027) (462167116599310453205840691200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-69144868676514091838889375 : Int) * 3697336932794483625646725529600 + (-179751323367617771634505841907 : Int) * 1155417791498276133014601728) * (3697336932794483625646725529600 : Int) = (-401014903132462865518951841907 : Int) * 1155417791498276133014601728 * 3697336932794483625646725529600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) = N3.frac (-401014903132462865518951841907) (3697336932794483625646725529600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G016082P03.g.lo = N3.frac (-46900221) (68719476736) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G016082P03.g.hi = N3.frac (-750403533) (1099511627776) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G016082P03.l.lo = N3.frac (100739374473) (2199023255552) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G016082P03.l.hi = N3.frac (100739374475) (2199023255552) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G016082P03.a.lo = N3.frac (-15670652601) (1099511627776) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G016082P03.a.hi = N3.frac (-15670652599) (1099511627776) := by simp only [q11EdgeS005G016082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G016082PE.getD 3 dflt).g.lo = q11EdgeS005G016082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G016082PE.getD 3 dflt).g.lo = N3.frac (-46900221) (68719476736) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G016082PE.getD 3 dflt).g.hi = q11EdgeS005G016082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G016082PE.getD 3 dflt).g.hi = N3.frac (-750403533) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G016082PE.getD 3 dflt).l.lo = q11EdgeS005G016082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G016082PE.getD 3 dflt).l.lo = N3.frac (100739374473) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G016082PE.getD 3 dflt).l.hi = q11EdgeS005G016082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G016082PE.getD 3 dflt).l.hi = N3.frac (100739374475) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G016082PE.getD 3 dflt).a.lo = q11EdgeS005G016082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G016082PE.getD 3 dflt).a.lo = N3.frac (-15670652601) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G016082PE.getD 3 dflt).a.hi = q11EdgeS005G016082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G016082PE.getD 3 dflt).a.hi = N3.frac (-15670652599) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-39297764230740000 : Int) * (100739374475 : Int) * (2310835582996552266029203456 : Int) = (-123713505839711786448796875 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) = N3.frac (-123713505839711786448796875) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-39297764230740000 : Int) * (100739374473 : Int) * (2310835582996552266029203456 : Int) = (-123713505837255676184375625 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) = N3.frac (-123713505837255676184375625) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (254988753985826456941153484800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-3120602123895230309 : Int) * (-15670652599 : Int) * (254988753985826456941153484800 : Int) = (1686271440802196925704635279 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi) = N3.frac (1686271440802196925704635279) (254988753985826456941153484800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-3120602123895230309 : Int) * (-15670652601 : Int) * (7394673865588967251293451059200 : Int) = (48901871789504915093224883709 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo) = N3.frac (48901871789504915093224883709) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (254988753985826456941153484800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-123713505839711786448796875 : Int) * 254988753985826456941153484800 + (1686271440802196925704635279 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (-346981346903814005790715576909 : Int) * 2310835582996552266029203456 * 254988753985826456941153484800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) = N3.frac (-346981346903814005790715576909) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-123713505837255676184375625 : Int) * 7394673865588967251293451059200 + (48901871789504915093224883709 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (-346981346889713248696777116291 : Int) * 2310835582996552266029203456 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) = N3.frac (-346981346889713248696777116291) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G016082P04.g.lo = N3.frac (-7487790683) (1099511627776) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G016082P04.g.hi = N3.frac (-935973835) (137438953472) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G016082P04.l.lo = N3.frac (7499236775) (137438953472) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G016082P04.l.hi = N3.frac (119987788401) (2199023255552) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G016082P04.a.lo = N3.frac (-146103783797) (1099511627776) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G016082P04.a.hi = N3.frac (-146103783795) (1099511627776) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G016082PE.getD 4 dflt).g.lo = q11EdgeS005G016082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G016082PE.getD 4 dflt).g.lo = N3.frac (-7487790683) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G016082PE.getD 4 dflt).g.hi = q11EdgeS005G016082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G016082PE.getD 4 dflt).g.hi = N3.frac (-935973835) (137438953472) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G016082PE.getD 4 dflt).l.lo = q11EdgeS005G016082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G016082PE.getD 4 dflt).l.lo = N3.frac (7499236775) (137438953472) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G016082PE.getD 4 dflt).l.hi = q11EdgeS005G016082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G016082PE.getD 4 dflt).l.hi = N3.frac (119987788401) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G016082PE.getD 4 dflt).a.lo = q11EdgeS005G016082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G016082PE.getD 4 dflt).a.lo = N3.frac (-146103783797) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G016082PE.getD 4 dflt).a.hi = q11EdgeS005G016082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G016082PE.getD 4 dflt).a.hi = N3.frac (-146103783795) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-39297764230740000 : Int) * (119987788401 : Int) * (2310835582996552266029203456 : Int) = (-147351619348450551863960625 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) = N3.frac (-147351619348450551863960625) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (144427223937284516626825216 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-39297764230740000 : Int) * (7499236775 : Int) * (144427223937284516626825216 : Int) = (-9209476209201406045734375 : Int) * 33627083510459521 * 137438953472 := by decide +kernel
  have hBridge244 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) = N3.frac (-9209476209201406045734375) (144427223937284516626825216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-3120602123895230309 : Int) * (-146103783795 : Int) * (1478934773117793450258690211840 : Int) = (91186355603961306459573408531 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi) = N3.frac (91186355603961306459573408531) (1478934773117793450258690211840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-3120602123895230309 : Int) * (-146103783797 : Int) * (7394673865588967251293451059200 : Int) = (455931778026047736545657503273 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo) = N3.frac (455931778026047736545657503273) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-147351619348450551863960625 : Int) * 1478934773117793450258690211840 + (91186355603961306459573408531 : Int) * 2310835582996552266029203456) * (1478934773117793450258690211840 : Int) = (-3118680779047046733361391469 : Int) * 2310835582996552266029203456 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) = N3.frac (-3118680779047046733361391469) (1478934773117793450258690211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (144427223937284516626825216 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-9209476209201406045734375 : Int) * 7394673865588967251293451059200 + (455931778026047736545657503273 : Int) * 144427223937284516626825216) * (7394673865588967251293451059200 : Int) = (-15593403885064252995942496727 : Int) * 144427223937284516626825216 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) = N3.frac (-15593403885064252995942496727) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G016082P05.g.lo = N3.frac (-16365853999) (1099511627776) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G016082P05.g.hi = N3.frac (-16365853995) (1099511627776) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G016082P05.l.lo = N3.frac (168777480797) (2199023255552) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G016082P05.l.hi = N3.frac (168777480799) (2199023255552) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G016082P05.a.lo = N3.frac (-68136298873) (274877906944) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G016082P05.a.hi = N3.frac (-136272597745) (549755813888) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G016082PE.getD 5 dflt).g.lo = q11EdgeS005G016082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G016082PE.getD 5 dflt).g.lo = N3.frac (-16365853999) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G016082PE.getD 5 dflt).g.hi = q11EdgeS005G016082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G016082PE.getD 5 dflt).g.hi = N3.frac (-16365853995) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G016082PE.getD 5 dflt).l.lo = q11EdgeS005G016082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G016082PE.getD 5 dflt).l.lo = N3.frac (168777480797) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G016082PE.getD 5 dflt).l.hi = q11EdgeS005G016082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G016082PE.getD 5 dflt).l.hi = N3.frac (168777480799) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G016082PE.getD 5 dflt).a.lo = q11EdgeS005G016082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G016082PE.getD 5 dflt).a.lo = N3.frac (-68136298873) (274877906944) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G016082PE.getD 5 dflt).a.hi = q11EdgeS005G016082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G016082PE.getD 5 dflt).a.hi = N3.frac (-136272597745) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (79683985620570767794110464 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-39297764230740000 : Int) * (168777480799 : Int) * (79683985620570767794110464 : Int) = (-7147174189544557495216875 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) = N3.frac (-7147174189544557495216875) (79683985620570767794110464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-39297764230740000 : Int) * (168777480797 : Int) * (2310835582996552266029203456 : Int) = (-207268051494336057096868125 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) = N3.frac (-207268051494336057096868125) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (739467386558896725129345105920 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-3120602123895230309 : Int) * (-136272597745 : Int) * (739467386558896725129345105920 : Int) = (85050511590353474484497810641 : Int) * 6725416702091904200 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi) = N3.frac (85050511590353474484497810641) (739467386558896725129345105920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-3120602123895230309 : Int) * (-68136298873 : Int) * (1848668466397241812823362764800 : Int) = (212626278977443987273192141757 : Int) * 6725416702091904200 * 274877906944 := by decide +kernel
  have hBridge302 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo) = N3.frac (212626278977443987273192141757) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (79683985620570767794110464 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (739467386558896725129345105920 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (739467386558896725129345105920 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-7147174189544557495216875 : Int) * 739467386558896725129345105920 + (85050511590353474484497810641 : Int) * 79683985620570767794110464) * (739467386558896725129345105920 : Int) = (18724735111379980928885210641 : Int) * 79683985620570767794110464 * 739467386558896725129345105920 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) = N3.frac (18724735111379980928885210641) (739467386558896725129345105920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-207268051494336057096868125 : Int) * 1848668466397241812823362764800 + (212626278977443987273192141757 : Int) * 2310835582996552266029203456) * (1848668466397241812823362764800 : Int) = (46811837781975141595697641757 : Int) * 2310835582996552266029203456 * 1848668466397241812823362764800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) = N3.frac (46811837781975141595697641757) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G016082P06.g.lo = N3.frac (-29123674763) (1099511627776) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G016082P06.g.hi = N3.frac (-3640459345) (137438953472) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G016082P06.l.lo = N3.frac (243381572211) (2199023255552) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G016082P06.l.hi = N3.frac (243381572215) (2199023255552) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G016082P06.a.lo = N3.frac (-392058888787) (1099511627776) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G016082P06.a.hi = N3.frac (-392058888785) (1099511627776) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G016082PE.getD 6 dflt).g.lo = q11EdgeS005G016082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G016082PE.getD 6 dflt).g.lo = N3.frac (-29123674763) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G016082PE.getD 6 dflt).g.hi = q11EdgeS005G016082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G016082PE.getD 6 dflt).g.hi = N3.frac (-3640459345) (137438953472) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G016082PE.getD 6 dflt).l.lo = q11EdgeS005G016082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G016082PE.getD 6 dflt).l.lo = N3.frac (243381572211) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G016082PE.getD 6 dflt).l.hi = q11EdgeS005G016082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G016082PE.getD 6 dflt).l.hi = N3.frac (243381572215) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G016082PE.getD 6 dflt).a.lo = q11EdgeS005G016082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G016082PE.getD 6 dflt).a.lo = N3.frac (-392058888787) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G016082PE.getD 6 dflt).a.hi = q11EdgeS005G016082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G016082PE.getD 6 dflt).a.hi = N3.frac (-392058888785) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-39297764230740000 : Int) * (243381572215 : Int) * (2310835582996552266029203456 : Int) = (-298885988844121601027784375 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) = N3.frac (-298885988844121601027784375) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-39297764230740000 : Int) * (243381572211 : Int) * (2310835582996552266029203456 : Int) = (-298885988839209380498941875 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) = N3.frac (-298885988839209380498941875) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-3120602123895230309 : Int) * (-392058888785 : Int) * (1478934773117793450258690211840 : Int) = (244691960206894978141638436913 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi) = N3.frac (244691960206894978141638436913) (1478934773117793450258690211840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-3120602123895230309 : Int) * (-392058888787 : Int) * (7394673865588967251293451059200 : Int) = (1223459801040716094955982645183 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo) = N3.frac (1223459801040716094955982645183) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-298885988844121601027784375 : Int) * 1478934773117793450258690211840 + (244691960206894978141638436913 : Int) * 2310835582996552266029203456) * (1478934773117793450258690211840 : Int) = (53404927346657153483856436913 : Int) * 2310835582996552266029203456 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) = N3.frac (53404927346657153483856436913) (1478934773117793450258690211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-298885988839209380498941875 : Int) * 7394673865588967251293451059200 + (1223459801040716094955982645183 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (267024636755246077359368645183 : Int) * 2310835582996552266029203456 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) = N3.frac (267024636755246077359368645183) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G016082P07.g.lo = N3.frac (-5902764525) (137438953472) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G016082P07.g.hi = N3.frac (-2951382231) (68719476736) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G016082P07.l.lo = N3.frac (338786437257) (2199023255552) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G016082P07.l.hi = N3.frac (10587076225) (68719476736) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G016082P07.a.lo = N3.frac (-251324825475) (549755813888) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G016082P07.a.hi = N3.frac (-125662412737) (274877906944) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G016082PE.getD 7 dflt).g.lo = q11EdgeS005G016082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G016082PE.getD 7 dflt).g.lo = N3.frac (-5902764525) (137438953472) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G016082PE.getD 7 dflt).g.hi = q11EdgeS005G016082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G016082PE.getD 7 dflt).g.hi = N3.frac (-2951382231) (68719476736) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G016082PE.getD 7 dflt).l.lo = q11EdgeS005G016082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G016082PE.getD 7 dflt).l.lo = N3.frac (338786437257) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G016082PE.getD 7 dflt).l.hi = q11EdgeS005G016082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G016082PE.getD 7 dflt).l.hi = N3.frac (10587076225) (68719476736) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G016082PE.getD 7 dflt).a.lo = q11EdgeS005G016082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G016082PE.getD 7 dflt).a.lo = N3.frac (-251324825475) (549755813888) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G016082PE.getD 7 dflt).a.hi = q11EdgeS005G016082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G016082PE.getD 7 dflt).a.hi = N3.frac (-125662412737) (274877906944) := hBridge377.trans hBridge366
  have hInt379 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (72213611968642258313412608 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-39297764230740000 : Int) * (10587076225 : Int) * (72213611968642258313412608 : Int) = (-13001513293216339629890625 : Int) * 33627083510459521 * 68719476736 := by decide +kernel
  have hBridge383 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) = N3.frac (-13001513293216339629890625) (72213611968642258313412608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-39297764230740000 : Int) * (338786437257 : Int) * (2310835582996552266029203456 : Int) = (-416048422996811746271255625 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) = N3.frac (-416048422996811746271255625) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-3120602123895230309 : Int) * (-125662412737 : Int) * (1848668466397241812823362764800 : Int) = (392142392080881241235230045733 : Int) * 6725416702091904200 * 274877906944 := by decide +kernel
  have hBridge393 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi) = N3.frac (392142392080881241235230045733) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (147893477311779345025869021184 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-3120602123895230309 : Int) * (-251324825475 : Int) * (147893477311779345025869021184 : Int) = (31371391366595323383774212871 : Int) * 6725416702091904200 * 549755813888 := by decide +kernel
  have hBridge398 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo) = N3.frac (31371391366595323383774212871) (147893477311779345025869021184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (72213611968642258313412608 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-13001513293216339629890625 : Int) * 1848668466397241812823362764800 + (392142392080881241235230045733 : Int) * 72213611968642258313412608) * (1848668466397241812823362764800 : Int) = (59303651774542946710030045733 : Int) * 72213611968642258313412608 * 1848668466397241812823362764800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)) = N3.frac (59303651774542946710030045733) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (147893477311779345025869021184 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (147893477311779345025869021184 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-416048422996811746271255625 : Int) * 147893477311779345025869021184 + (31371391366595323383774212871 : Int) * 2310835582996552266029203456) * (147893477311779345025869021184 : Int) = (4744292294799371622413852871 : Int) * 2310835582996552266029203456 * 147893477311779345025869021184 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)) = N3.frac (4744292294799371622413852871) (147893477311779345025869021184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G016082P08.g.lo = N3.frac (-35896736281) (549755813888) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G016082P08.g.hi = N3.frac (-35896736273) (549755813888) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G016082P08.l.lo = N3.frac (224818587055) (1099511627776) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G016082P08.l.hi = N3.frac (56204646769) (274877906944) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G016082P08.a.lo = N3.frac (-603310102297) (1099511627776) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G016082P08.a.hi = N3.frac (-603310102295) (1099511627776) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G016082PE.getD 8 dflt).g.lo = q11EdgeS005G016082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G016082PE.getD 8 dflt).g.lo = N3.frac (-35896736281) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G016082PE.getD 8 dflt).g.hi = q11EdgeS005G016082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G016082PE.getD 8 dflt).g.hi = N3.frac (-35896736273) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G016082PE.getD 8 dflt).l.lo = q11EdgeS005G016082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G016082PE.getD 8 dflt).l.lo = N3.frac (224818587055) (1099511627776) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G016082PE.getD 8 dflt).l.hi = q11EdgeS005G016082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G016082PE.getD 8 dflt).l.hi = N3.frac (56204646769) (274877906944) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G016082PE.getD 8 dflt).a.lo = q11EdgeS005G016082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G016082PE.getD 8 dflt).a.lo = N3.frac (-603310102297) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G016082PE.getD 8 dflt).a.hi = q11EdgeS005G016082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G016082PE.getD 8 dflt).a.hi = N3.frac (-603310102295) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-39297764230740000 : Int) * (56204646769 : Int) * (288854447874569033253650432 : Int) = (-69022404918755772233720625 : Int) * 33627083510459521 * 274877906944 := by decide +kernel
  have hBridge431 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) = N3.frac (-69022404918755772233720625) (288854447874569033253650432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-39297764230740000 : Int) * (224818587055 : Int) * (1155417791498276133014601728 : Int) = (-276089619649233931158459375 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge436 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) = N3.frac (-276089619649233931158459375) (1155417791498276133014601728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-3120602123895230309 : Int) * (-603310102295 : Int) * (1478934773117793450258690211840 : Int) = (376538157317845132317074891831 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi) = N3.frac (376538157317845132317074891831) (1478934773117793450258690211840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-3120602123895230309 : Int) * (-603310102297 : Int) * (7394673865588967251293451059200 : Int) = (1882690786595466865833164919773 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo) = N3.frac (1882690786595466865833164919773) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-69022404918755772233720625 : Int) * 1478934773117793450258690211840 + (376538157317845132317074891831 : Int) * 288854447874569033253650432) * (1478934773117793450258690211840 : Int) = (23143444133815578480425291831 : Int) * 288854447874569033253650432 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi)) = N3.frac (23143444133815578480425291831) (1478934773117793450258690211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-276089619649233931158459375 : Int) * 7394673865588967251293451059200 + (1882690786595466865833164919773 : Int) * 1155417791498276133014601728) * (7394673865588967251293451059200 : Int) = (115717220840369706419024919773 : Int) * 1155417791498276133014601728 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo)) = N3.frac (115717220840369706419024919773) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G016082F00.g.lo = N3.frac (58214656941) (274877906944) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G016082F00.g.hi = N3.frac (116429313885) (549755813888) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G016082F00.l.lo = N3.frac (464550190819) (1099511627776) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G016082F00.l.hi = N3.frac (116137547705) (274877906944) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G016082F00.a.lo = N3.frac (895819029117) (1099511627776) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G016082F00.a.hi = N3.frac (6998586165) (8589934592) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G016082FE.getD 0 dflt).g.lo = q11EdgeS005G016082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G016082FE.getD 0 dflt).g.lo = N3.frac (58214656941) (274877906944) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G016082FE.getD 0 dflt).g.hi = q11EdgeS005G016082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G016082FE.getD 0 dflt).g.hi = N3.frac (116429313885) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G016082FE.getD 0 dflt).l.lo = q11EdgeS005G016082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G016082FE.getD 0 dflt).l.lo = N3.frac (464550190819) (1099511627776) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G016082FE.getD 0 dflt).l.hi = q11EdgeS005G016082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G016082FE.getD 0 dflt).l.hi = N3.frac (116137547705) (274877906944) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G016082FE.getD 0 dflt).a.lo = q11EdgeS005G016082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G016082FE.getD 0 dflt).a.lo = N3.frac (895819029117) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G016082FE.getD 0 dflt).a.hi = q11EdgeS005G016082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G016082FE.getD 0 dflt).a.hi = N3.frac (6998586165) (8589934592) := hBridge473.trans hBridge462
  have hInt475 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-39297764230740000 : Int) * (116137547705 : Int) * (288854447874569033253650432 : Int) = (-142623311501481543045365625 : Int) * 33627083510459521 * 274877906944 := by decide +kernel
  have hBridge479 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) = N3.frac (-142623311501481543045365625) (288854447874569033253650432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-39297764230740000 : Int) * (464550190819 : Int) * (1155417791498276133014601728 : Int) = (-570493246004698117049251875 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge484 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) = N3.frac (-570493246004698117049251875) (1155417791498276133014601728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (11554177914982761330146017280 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-3120602123895230309 : Int) * (6998586165 : Int) * (11554177914982761330146017280 : Int) = (-4367960570152554950011214997 : Int) * 6725416702091904200 * 8589934592 := by decide +kernel
  have hBridge489 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi) = N3.frac (-4367960570152554950011214997) (11554177914982761330146017280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-3120602123895230309 : Int) * (895819029117 : Int) * (7394673865588967251293451059200 : Int) = (-2795494764888273361635491907153 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo) = N3.frac (-2795494764888273361635491907153) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (11554177914982761330146017280 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (11554177914982761330146017280 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-142623311501481543045365625 : Int) * 11554177914982761330146017280 + (-4367960570152554950011214997 : Int) * 288854447874569033253650432) * (11554177914982761330146017280 : Int) = (-10072893030211816671825839997 : Int) * 288854447874569033253650432 * 11554177914982761330146017280 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)) = N3.frac (-10072893030211816671825839997) (11554177914982761330146017280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-570493246004698117049251875 : Int) * 7394673865588967251293451059200 + (-2795494764888273361635491907153 : Int) * 1155417791498276133014601728) * (7394673865588967251293451059200 : Int) = (-6446651539318341310750703907153 : Int) * 1155417791498276133014601728 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)) = N3.frac (-6446651539318341310750703907153) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G016082F01.g.lo = N3.frac (945485415125) (1099511627776) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G016082F01.g.hi = N3.frac (472742708101) (549755813888) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G016082F01.l.lo = N3.frac (1883977258439) (2199023255552) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G016082F01.l.hi = N3.frac (1883977259457) (2199023255552) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G016082F01.a.lo = N3.frac (1220775662787) (1099511627776) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G016082F01.a.hi = N3.frac (1220775662789) (1099511627776) := by simp only [q11EdgeS005G016082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G016082FE.getD 1 dflt).g.lo = q11EdgeS005G016082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G016082FE.getD 1 dflt).g.lo = N3.frac (945485415125) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G016082FE.getD 1 dflt).g.hi = q11EdgeS005G016082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G016082FE.getD 1 dflt).g.hi = N3.frac (472742708101) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G016082FE.getD 1 dflt).l.lo = q11EdgeS005G016082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G016082FE.getD 1 dflt).l.lo = N3.frac (1883977258439) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G016082FE.getD 1 dflt).l.hi = q11EdgeS005G016082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G016082FE.getD 1 dflt).l.hi = N3.frac (1883977259457) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G016082FE.getD 1 dflt).a.lo = q11EdgeS005G016082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G016082FE.getD 1 dflt).a.lo = N3.frac (1220775662787) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G016082FE.getD 1 dflt).a.hi = q11EdgeS005G016082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G016082FE.getD 1 dflt).a.hi = N3.frac (1220775662789) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-39297764230740000 : Int) * (1883977259457 : Int) * (2310835582996552266029203456 : Int) = (-2313627942444277093597130625 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) = N3.frac (-2313627942444277093597130625) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-39297764230740000 : Int) * (1883977258439 : Int) * (2310835582996552266029203456 : Int) = (-2313627941194116969006714375 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) = N3.frac (-2313627941194116969006714375) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-3120602123895230309 : Int) * (1220775662789 : Int) * (7394673865588967251293451059200 : Int) = (-3809555126098960874865276271801 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi) = N3.frac (-3809555126098960874865276271801) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-3120602123895230309 : Int) * (1220775662787 : Int) * (7394673865588967251293451059200 : Int) = (-3809555126092719670617485811183 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo) = N3.frac (-3809555126092719670617485811183) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-2313627942444277093597130625 : Int) * 7394673865588967251293451059200 + (-3809555126098960874865276271801 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (-11213164541920647574376094271801 : Int) * 2310835582996552266029203456 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) = N3.frac (-11213164541920647574376094271801) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-2313627941194116969006714375 : Int) * 7394673865588967251293451059200 + (-3809555126092719670617485811183 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (-11213164537913893971438971811183 : Int) * 2310835582996552266029203456 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) = N3.frac (-11213164537913893971438971811183) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G016082F02.g.lo = N3.frac (1039069533145) (549755813888) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G016082F02.g.hi = N3.frac (2078139070613) (1099511627776) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G016082F02.l.lo = N3.frac (81659663661) (68719476736) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G016082F02.l.hi = N3.frac (1306554619965) (1099511627776) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G016082F02.a.lo = N3.frac (1370137243489) (1099511627776) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G016082F02.a.hi = N3.frac (1370137243491) (1099511627776) := by simp only [q11EdgeS005G016082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G016082FE.getD 2 dflt).g.lo = q11EdgeS005G016082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G016082FE.getD 2 dflt).g.lo = N3.frac (1039069533145) (549755813888) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G016082FE.getD 2 dflt).g.hi = q11EdgeS005G016082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G016082FE.getD 2 dflt).g.hi = N3.frac (2078139070613) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G016082FE.getD 2 dflt).l.lo = q11EdgeS005G016082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G016082FE.getD 2 dflt).l.lo = N3.frac (81659663661) (68719476736) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G016082FE.getD 2 dflt).l.hi = q11EdgeS005G016082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G016082FE.getD 2 dflt).l.hi = N3.frac (1306554619965) (1099511627776) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G016082FE.getD 2 dflt).a.lo = q11EdgeS005G016082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G016082FE.getD 2 dflt).a.lo = N3.frac (1370137243489) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G016082FE.getD 2 dflt).a.hi = q11EdgeS005G016082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G016082FE.getD 2 dflt).a.hi = N3.frac (1370137243491) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (39841992810285383897055232 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-39297764230740000 : Int) * (1306554619965 : Int) * (39841992810285383897055232 : Int) = (-55328314019362792317590625 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge575 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) = N3.frac (-55328314019362792317590625) (39841992810285383897055232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (72213611968642258313412608 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-39297764230740000 : Int) * (81659663661 : Int) * (72213611968642258313412608 : Int) = (-100282569053484524910598125 : Int) * 33627083510459521 * 68719476736 := by decide +kernel
  have hBridge580 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) = N3.frac (-100282569053484524910598125) (72213611968642258313412608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (165277348865447067595571200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-3120602123895230309 : Int) * (1370137243491 : Int) * (165277348865447067595571200 : Int) = (-95564542412238683070469059 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi) = N3.frac (-95564542412238683070469059) (165277348865447067595571200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-3120602123895230309 : Int) * (1370137243489 : Int) * (7394673865588967251293451059200 : Int) = (-4275653192059729715008065708101 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo) = N3.frac (-4275653192059729715008065708101) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (39841992810285383897055232 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (165277348865447067595571200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-55328314019362792317590625 : Int) * 165277348865447067595571200 + (-95564542412238683070469059 : Int) * 39841992810285383897055232) * (7394673865588967251293451059200 : Int) = (-14544588274059705173400676168719 : Int) * 39841992810285383897055232 * 165277348865447067595571200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)) = N3.frac (-14544588274059705173400676168719) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (72213611968642258313412608 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-100282569053484524910598125 : Int) * 7394673865588967251293451059200 + (-4275653192059729715008065708101 : Int) * 72213611968642258313412608) * (7394673865588967251293451059200 : Int) = (-14544588263136545065853313708101 : Int) * 72213611968642258313412608 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)) = N3.frac (-14544588263136545065853313708101) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G016082F03.g.lo = N3.frac (3531248464861) (1099511627776) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G016082F03.g.hi = N3.frac (882812116217) (274877906944) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G016082F03.l.lo = N3.frac (794323446915) (549755813888) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G016082F03.l.hi = N3.frac (1588646893831) (1099511627776) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G016082F03.a.lo = N3.frac (1452910505089) (1099511627776) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G016082F03.a.hi = N3.frac (1452910505091) (1099511627776) := by simp only [q11EdgeS005G016082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G016082FE.getD 3 dflt).g.lo = q11EdgeS005G016082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G016082FE.getD 3 dflt).g.lo = N3.frac (3531248464861) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G016082FE.getD 3 dflt).g.hi = q11EdgeS005G016082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G016082FE.getD 3 dflt).g.hi = N3.frac (882812116217) (274877906944) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G016082FE.getD 3 dflt).l.lo = q11EdgeS005G016082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G016082FE.getD 3 dflt).l.lo = N3.frac (794323446915) (549755813888) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G016082FE.getD 3 dflt).l.hi = q11EdgeS005G016082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G016082FE.getD 3 dflt).l.hi = N3.frac (1588646893831) (1099511627776) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G016082FE.getD 3 dflt).a.lo = q11EdgeS005G016082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G016082FE.getD 3 dflt).a.lo = N3.frac (1452910505089) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G016082FE.getD 3 dflt).a.hi = q11EdgeS005G016082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G016082FE.getD 3 dflt).a.hi = N3.frac (1452910505091) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-39297764230740000 : Int) * (1588646893831 : Int) * (1155417791498276133014601728 : Int) = (-1950945971239627442705154375 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge623 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) = N3.frac (-1950945971239627442705154375) (1155417791498276133014601728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-39297764230740000 : Int) * (794323446915 : Int) * (577708895749138066507300864 : Int) = (-975472985619199693786471875 : Int) * 33627083510459521 * 549755813888 := by decide +kernel
  have hBridge628 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) = N3.frac (-975472985619199693786471875) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-3120602123895230309 : Int) * (1452910505091 : Int) * (7394673865588967251293451059200 : Int) = (-4533955608016666428614962003119 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi) = N3.frac (-4533955608016666428614962003119) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-3120602123895230309 : Int) * (1452910505089 : Int) * (7394673865588967251293451059200 : Int) = (-4533955608010425224367171542501 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo) = N3.frac (-4533955608010425224367171542501) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-1950945971239627442705154375 : Int) * 7394673865588967251293451059200 + (-4533955608016666428614962003119 : Int) * 1155417791498276133014601728) * (7394673865588967251293451059200 : Int) = (-17020009823950282061927950003119 : Int) * 1155417791498276133014601728 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)) = N3.frac (-17020009823950282061927950003119) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-975472985619199693786471875 : Int) * 7394673865588967251293451059200 + (-4533955608010425224367171542501 : Int) * 577708895749138066507300864) * (7394673865588967251293451059200 : Int) = (-17020009823936181304834011542501 : Int) * 577708895749138066507300864 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)) = N3.frac (-17020009823936181304834011542501) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G016082F04.g.lo = N3.frac (5237355775827) (1099511627776) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G016082F04.g.hi = N3.frac (5237355775835) (1099511627776) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G016082F04.l.lo = N3.frac (1816137451041) (1099511627776) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G016082F04.l.hi = N3.frac (908068725521) (549755813888) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G016082F04.a.lo = N3.frac (752476767797) (549755813888) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G016082F04.a.hi = N3.frac (376238383899) (274877906944) := by simp only [q11EdgeS005G016082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G016082FE.getD 4 dflt).g.lo = q11EdgeS005G016082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G016082FE.getD 4 dflt).g.lo = N3.frac (5237355775827) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G016082FE.getD 4 dflt).g.hi = q11EdgeS005G016082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G016082FE.getD 4 dflt).g.hi = N3.frac (5237355775835) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G016082FE.getD 4 dflt).l.lo = q11EdgeS005G016082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G016082FE.getD 4 dflt).l.lo = N3.frac (1816137451041) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G016082FE.getD 4 dflt).l.hi = q11EdgeS005G016082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G016082FE.getD 4 dflt).l.hi = N3.frac (908068725521) (549755813888) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G016082FE.getD 4 dflt).a.lo = q11EdgeS005G016082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G016082FE.getD 4 dflt).a.lo = N3.frac (752476767797) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G016082FE.getD 4 dflt).a.hi = q11EdgeS005G016082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G016082FE.getD 4 dflt).a.hi = N3.frac (376238383899) (274877906944) := hBridge665.trans hBridge654
  have hInt667 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-39297764230740000 : Int) * (908068725521 : Int) * (577708895749138066507300864 : Int) = (-1115158458776025399084860625 : Int) * 33627083510459521 * 549755813888 := by decide +kernel
  have hBridge671 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.hi) = N3.frac (-1115158458776025399084860625) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-39297764230740000 : Int) * (1816137451041 : Int) * (1155417791498276133014601728 : Int) = (-2230316917550822743037510625 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.lo) = N3.frac (-2230316917550822743037510625) (1155417791498276133014601728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-3120602123895230309 : Int) * (376238383899 : Int) * (1848668466397241812823362764800 : Int) = (-1174090299886128422252562394791 : Int) * 6725416702091904200 * 274877906944 := by decide +kernel
  have hBridge681 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.hi) = N3.frac (-1174090299886128422252562394791) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-3120602123895230309 : Int) * (752476767797 : Int) * (3697336932794483625646725529600 : Int) = (-2348180599769136242381229559273 : Int) * 6725416702091904200 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.lo) = N3.frac (-2348180599769136242381229559273) (3697336932794483625646725529600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-1115158458776025399084860625 : Int) * 1848668466397241812823362764800 + (-1174090299886128422252562394791 : Int) * 577708895749138066507300864) * (1848668466397241812823362764800 : Int) = (-4742597367969409699324116394791 : Int) * 577708895749138066507300864 * 1848668466397241812823362764800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.hi)) = N3.frac (-4742597367969409699324116394791) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-2230316917550822743037510625 : Int) * 3697336932794483625646725529600 + (-2348180599769136242381229559273 : Int) * 1155417791498276133014601728) * (3697336932794483625646725529600 : Int) = (-9485194735931769020101263559273 : Int) * 1155417791498276133014601728 * 3697336932794483625646725529600 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.lo)) = N3.frac (-9485194735931769020101263559273) (3697336932794483625646725529600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G016082E0.g.lo = N3.frac (16322873219) (274877906944) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G016082E0.g.hi = N3.frac (16322873229) (274877906944) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G016082E0.l.lo = N3.frac (422047683391) (2199023255552) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G016082E0.l.hi = N3.frac (422047683511) (2199023255552) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G016082E0.a.lo = N3.frac (580203910791) (1099511627776) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G016082E0.a.hi = N3.frac (580203910793) (1099511627776) := by simp only [q11EdgeS005G016082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-39297764230740000 : Int) * (422047683511 : Int) * (2310835582996552266029203456 : Int) = (-518297823773289121791504375 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) = N3.frac (-518297823773289121791504375) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-39297764230740000 : Int) * (422047683391 : Int) * (2310835582996552266029203456 : Int) = (-518297823625922505926229375 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) = N3.frac (-518297823625922505926229375) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-3120602123895230309 : Int) * (580203910793 : Int) * (7394673865588967251293451059200 : Int) = (-1810585556312954539881225825037 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi) = N3.frac (-1810585556312954539881225825037) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-3120602123895230309 : Int) * (580203910791 : Int) * (7394673865588967251293451059200 : Int) = (-1810585556306713335633435364419 : Int) * 6725416702091904200 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo) = N3.frac (-1810585556306713335633435364419) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-518297823773289121791504375 : Int) * 7394673865588967251293451059200 + (-1810585556312954539881225825037 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (-3469138592387479729614039825037 : Int) * 2310835582996552266029203456 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)) = N3.frac (-3469138592387479729614039825037) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-518297823625922505926229375 : Int) * 7394673865588967251293451059200 + (-1810585556306713335633435364419 : Int) * 2310835582996552266029203456) * (7394673865588967251293451059200 : Int) = (-3469138591909665354597369364419 : Int) * 2310835582996552266029203456 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)) = N3.frac (-3469138591909665354597369364419) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G016082E2.g.lo = N3.frac (-191599904713) (549755813888) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G016082E2.g.hi = N3.frac (-47899976175) (137438953472) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G016082E2.l.lo = N3.frac (1218008175913) (2199023255552) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G016082E2.l.hi = N3.frac (609004087973) (1099511627776) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G016082E2.a.lo = N3.frac (-508691432745) (549755813888) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G016082E2.a.hi = N3.frac (-63586429093) (68719476736) := by simp only [q11EdgeS005G016082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-39297764230740000 : Int) * (609004087973 : Int) * (1155417791498276133014601728 : Int) = (-747890595772493613465313125 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge743 : (q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.hi) = N3.frac (-747890595772493613465313125) (1155417791498276133014601728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-39297764230740000 : Int) * (1218008175913 : Int) * (2310835582996552266029203456 : Int) = (-1495781191504461407567675625 : Int) * 33627083510459521 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.lo) = N3.frac (-1495781191504461407567675625) (2310835582996552266029203456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-3120602123895230309 : Int) * (-63586429093 : Int) * (462167116599310453205840691200 : Int) = (198427945678529263004132979737 : Int) * 6725416702091904200 * 68719476736 := by decide +kernel
  have hBridge753 : (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.hi) = N3.frac (198427945678529263004132979737) (462167116599310453205840691200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (739467386558896725129345105920 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-3120602123895230309 : Int) * (-508691432745 : Int) * (739467386558896725129345105920 : Int) = (317484713086270941231391813641 : Int) * 6725416702091904200 * 549755813888 := by decide +kernel
  have hBridge758 : (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.lo) = N3.frac (317484713086270941231391813641) (739467386558896725129345105920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (1155417791498276133014601728 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-747890595772493613465313125 : Int) * 462167116599310453205840691200 + (198427945678529263004132979737 : Int) * 1155417791498276133014601728) * (462167116599310453205840691200 : Int) = (-100728292630468182381992270263 : Int) * 1155417791498276133014601728 * 462167116599310453205840691200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.hi)) = N3.frac (-100728292630468182381992270263) (462167116599310453205840691200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (2310835582996552266029203456 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (739467386558896725129345105920 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (739467386558896725129345105920 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-1495781191504461407567675625 : Int) * 739467386558896725129345105920 + (317484713086270941231391813641 : Int) * 2310835582996552266029203456) * (739467386558896725129345105920 : Int) = (-161165268195156709190264386359 : Int) * 2310835582996552266029203456 * 739467386558896725129345105920 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.lo)) = N3.frac (-161165268195156709190264386359) (739467386558896725129345105920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (184866846639724181282336276480 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-2015010503992219877763550458377 : Int) * 7394673865588967251293451059200 - (-1365585301136644559368109355857 : Int) * 7394673865588967251293451059200) * (184866846639724181282336276480 : Int) = (-16235630071389382959886027563 : Int) * 7394673865588967251293451059200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))) = N3.frac (-16235630071389382959886027563) (184866846639724181282336276480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (295786954623558690051738042368 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-2015010503978119120669611997759 : Int) * 295786954623558690051738042368 - (-54623412046029812658481912659 : Int) * 7394673865588967251293451059200) * (1848668466397241812823362764800 : Int) = (-162356300706843451051891045321 : Int) * 7394673865588967251293451059200 * 295786954623558690051738042368 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))) = N3.frac (-162356300706843451051891045321) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (184866846639724181282336276480 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (5777088957491380665073008640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-16235630071389382959886027563 : Int) * (5777088957491380665073008640000000000000 : Int) = (-37883136833241893573067397647 : Int) * 93750000000 * 184866846639724181282336276480 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)))) = N3.frac (-37883136833241893573067397647) (5777088957491380665073008640000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-162356300706843451051891045321 : Int) * (173312668724741419952190259200000000000000 : Int) = (-1136494104947904157363237317247 : Int) * 93750000000 * 1848668466397241812823362764800 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)))) = N3.frac (-1136494104947904157363237317247) (173312668724741419952190259200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (5777088957491380665073008640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (5777088957491380665073008640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 5777088957491380665073008640000000000000 + (-37883136833241893573067397647 : Int) * 1) * (5777088957491380665073008640000000000000 : Int) = (-37883136833241893573067397647 : Int) * 1 * 5777088957491380665073008640000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) = N3.frac (-37883136833241893573067397647) (5777088957491380665073008640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 173312668724741419952190259200000000000000 + (-1136494104947904157363237317247 : Int) * 1) * (173312668724741419952190259200000000000000 : Int) = (-1136494104947904157363237317247 : Int) * 1 * 173312668724741419952190259200000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) = N3.frac (-1136494104947904157363237317247) (173312668724741419952190259200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (295786954623558690051738042368 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-54623412046029812658481912659 : Int) * 3697336932794483625646725529600 - (-401014903132462865518951841907 : Int) * 295786954623558690051738042368) * (7394673865588967251293451059200 : Int) = (-563555494885819585424144132661 : Int) * 295786954623558690051738042368 * 3697336932794483625646725529600 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))) = N3.frac (-563555494885819585424144132661) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (10199550159433058277646139392 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-1365585301136644559368109355857 : Int) * 462167116599310453205840691200 - (-50126862892439155508240134027 : Int) * 7394673865588967251293451059200) * (10199550159433058277646139392 : Int) = (-777317923941542167222437533 : Int) * 7394673865588967251293451059200 * 462167116599310453205840691200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))) = N3.frac (-777317923941542167222437533) (10199550159433058277646139392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-563555494885819585424144132661 : Int) * (1 : Int) = (0 : Int) * 1 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (10199550159433058277646139392 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-777317923941542167222437533 : Int) * (1 : Int) = (0 : Int) * 1 * 10199550159433058277646139392 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (5777088957491380665073008640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (5777088957491380665073008640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-37883136833241893573067397647 : Int) * 1 + (0 : Int) * 5777088957491380665073008640000000000000) * (5777088957491380665073008640000000000000 : Int) = (-37883136833241893573067397647 : Int) * 5777088957491380665073008640000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) = N3.frac (-37883136833241893573067397647) (5777088957491380665073008640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-1136494104947904157363237317247 : Int) * 1 + (0 : Int) * 173312668724741419952190259200000000000000) * (173312668724741419952190259200000000000000 : Int) = (-1136494104947904157363237317247 : Int) * 173312668724741419952190259200000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) = N3.frac (-1136494104947904157363237317247) (173312668724741419952190259200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-50126862892439155508240134027 : Int) * 7394673865588967251293451059200 - (-346981346889713248696777116291 : Int) * 462167116599310453205840691200) * (7394673865588967251293451059200 : Int) = (-455048459389313239435065028141 : Int) * 462167116599310453205840691200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))) = N3.frac (-455048459389313239435065028141) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-401014903132462865518951841907 : Int) * 7394673865588967251293451059200 - (-346981346903814005790715576909 : Int) * 3697336932794483625646725529600) * (1478934773117793450258690211840 : Int) = (-91009691872222345049437621381 : Int) * 3697336932794483625646725529600 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))) = N3.frac (-91009691872222345049437621381) (1478934773117793450258690211840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (110920107983834508769401765888000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-455048459389313239435065028141 : Int) * (110920107983834508769401765888000000000000 : Int) = (-1960397113313116928185889835195863065673 : Int) * 15000000000 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)))) = N3.frac (-1960397113313116928185889835195863065673) (110920107983834508769401765888000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (22184021596766901753880353177600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-91009691872222345049437621381 : Int) * (22184021596766901753880353177600000000000 : Int) = (-392079422638324361713805810804932595393 : Int) * 15000000000 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)))) = N3.frac (-392079422638324361713805810804932595393) (22184021596766901753880353177600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (5777088957491380665073008640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (110920107983834508769401765888000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (554600539919172543847008829440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-37883136833241893573067397647 : Int) * 110920107983834508769401765888000000000000 + (-1960397113313116928185889835195863065673 : Int) * 5777088957491380665073008640000000000000) * (554600539919172543847008829440000000000000 : Int) = (-9801985570202365776920670958993785502477 : Int) * 5777088957491380665073008640000000000000 * 110920107983834508769401765888000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) = N3.frac (-9801985570202365776920670958993785502477) (554600539919172543847008829440000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (22184021596766901753880353177600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-1136494104947904157363237317247 : Int) * 22184021596766901753880353177600000000000 + (-392079422638324361713805810804932595393 : Int) * 173312668724741419952190259200000000000000) * (2773002699595862719235044147200000000000000 : Int) = (-49009927847974450893392192868428371500077 : Int) * 173312668724741419952190259200000000000000 * 22184021596766901753880353177600000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) = N3.frac (-49009927847974450893392192868428371500077) (2773002699595862719235044147200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-346981346903814005790715576909 : Int) * 7394673865588967251293451059200 - (-15593403885064252995942496727 : Int) * 7394673865588967251293451059200) * (3697336932794483625646725529600 : Int) = (-165693971509374876397386540091 : Int) * 7394673865588967251293451059200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))) = N3.frac (-165693971509374876397386540091) (3697336932794483625646725529600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-346981346889713248696777116291 : Int) * 1478934773117793450258690211840 - (-3118680779047046733361391469 : Int) * 7394673865588967251293451059200) * (3697336932794483625646725529600 : Int) = (-165693971497239007514985079473 : Int) * 7394673865588967251293451059200 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))) = N3.frac (-165693971497239007514985079473) (3697336932794483625646725529600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (1386501349797931359617522073600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-165693971509374876397386540091 : Int) * (1386501349797931359617522073600000000000000 : Int) = (-34288567060822820731491520083905300902139 : Int) * 375000000000 * 3697336932794483625646725529600 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)))) = N3.frac (-34288567060822820731491520083905300902139) (1386501349797931359617522073600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (462167116599310453205840691200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-165693971497239007514985079473 : Int) * (462167116599310453205840691200000000000000 : Int) = (-11429522352770478176069979781496967807739 : Int) * 375000000000 * 3697336932794483625646725529600 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)))) = N3.frac (-11429522352770478176069979781496967807739) (462167116599310453205840691200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (554600539919172543847008829440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (1386501349797931359617522073600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (924334233198620906411681382400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-9801985570202365776920670958993785502477 : Int) * 1386501349797931359617522073600000000000000 + (-34288567060822820731491520083905300902139 : Int) * 554600539919172543847008829440000000000000) * (924334233198620906411681382400000000000000 : Int) = (-39195687324219156782528798320926509772221 : Int) * 554600539919172543847008829440000000000000 * 1386501349797931359617522073600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) = N3.frac (-39195687324219156782528798320926509772221) (924334233198620906411681382400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (462167116599310453205840691200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-49009927847974450893392192868428371500077 : Int) * 462167116599310453205840691200000000000000 + (-11429522352770478176069979781496967807739 : Int) * 2773002699595862719235044147200000000000000) * (2773002699595862719235044147200000000000000 : Int) = (-117587061964597319949812071557410178346511 : Int) * 2773002699595862719235044147200000000000000 * 462167116599310453205840691200000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) = N3.frac (-117587061964597319949812071557410178346511) (2773002699595862719235044147200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-3118680779047046733361391469 : Int) * 1848668466397241812823362764800 - (46811837781975141595697641757 : Int) * 1478934773117793450258690211840) * (7394673865588967251293451059200 : Int) = (-202840755023135800049597524373 : Int) * 1478934773117793450258690211840 * 1848668466397241812823362764800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))) = N3.frac (-202840755023135800049597524373) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (739467386558896725129345105920 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-15593403885064252995942496727 : Int) * 739467386558896725129345105920 - (18724735111379980928885210641 : Int) * 7394673865588967251293451059200) * (7394673865588967251293451059200 : Int) = (-202840754998864062284794603137 : Int) * 7394673865588967251293451059200 * 739467386558896725129345105920 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))) = N3.frac (-202840754998864062284794603137) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (55460053991917254384700882944000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-202840755023135800049597524373 : Int) * (55460053991917254384700882944000000000000 : Int) = (-1058237224516078343494819042761591859201 : Int) * 7500000000 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)))) = N3.frac (-1058237224516078343494819042761591859201) (55460053991917254384700882944000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (18486684663972418128233627648000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-202840754998864062284794603137 : Int) * (18486684663972418128233627648000000000000 : Int) = (-352745741463150217568721071630290732223 : Int) * 7500000000 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)))) = N3.frac (-352745741463150217568721071630290732223) (18486684663972418128233627648000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (924334233198620906411681382400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (55460053991917254384700882944000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-39195687324219156782528798320926509772221 : Int) * 55460053991917254384700882944000000000000 + (-1058237224516078343494819042761591859201 : Int) * 924334233198620906411681382400000000000000) * (2773002699595862719235044147200000000000000 : Int) = (-170498923198461387522327347100859122276713 : Int) * 924334233198620906411681382400000000000000 * 55460053991917254384700882944000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))))) = N3.frac (-170498923198461387522327347100859122276713) (2773002699595862719235044147200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (18486684663972418128233627648000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-117587061964597319949812071557410178346511 : Int) * 18486684663972418128233627648000000000000 + (-352745741463150217568721071630290732223 : Int) * 2773002699595862719235044147200000000000000) * (2773002699595862719235044147200000000000000 : Int) = (-170498923184069852585120232301953788179961 : Int) * 2773002699595862719235044147200000000000000 * 18486684663972418128233627648000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))))) = N3.frac (-170498923184069852585120232301953788179961) (2773002699595862719235044147200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (739467386558896725129345105920 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((18724735111379980928885210641 : Int) * 7394673865588967251293451059200 - (267024636755246077359368645183 : Int) * 739467386558896725129345105920) * (7394673865588967251293451059200 : Int) = (-79777285641446268070516538773 : Int) * 739467386558896725129345105920 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo))) = N3.frac (-79777285641446268070516538773) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((46811837781975141595697641757 : Int) * 1478934773117793450258690211840 - (53404927346657153483856436913 : Int) * 1848668466397241812823362764800) * (7394673865588967251293451059200 : Int) = (-79777285605385201036491617537 : Int) * 1848668466397241812823362764800 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi))) = N3.frac (-79777285605385201036491617537) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (693250674898965679808761036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-79777285641446268070516538773 : Int) * (693250674898965679808761036800000000000000 : Int) = (-6415266613810233530064402726429983961463 : Int) * 93750000000 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)))) = N3.frac (-6415266613810233530064402726429983961463) (693250674898965679808761036800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (693250674898965679808761036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-79777285605385201036491617537 : Int) * (693250674898965679808761036800000000000000 : Int) = (-6415266610910393587633905263621260349147 : Int) * 93750000000 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)))) = N3.frac (-6415266610910393587633905263621260349147) (693250674898965679808761036800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (693250674898965679808761036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (184866846639724181282336276480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-170498923198461387522327347100859122276713 : Int) * 693250674898965679808761036800000000000000 + (-6415266613810233530064402726429983961463 : Int) * 2773002699595862719235044147200000000000000) * (184866846639724181282336276480000000000000 : Int) = (-13077332643580154776172330533771937208171 : Int) * 2773002699595862719235044147200000000000000 * 693250674898965679808761036800000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo))))) = N3.frac (-13077332643580154776172330533771937208171) (184866846639724181282336276480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (693250674898965679808761036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-170498923184069852585120232301953788179961 : Int) * 693250674898965679808761036800000000000000 + (-6415266610910393587633905263621260349147 : Int) * 2773002699595862719235044147200000000000000) * (2773002699595862719235044147200000000000000 : Int) = (-196159989627711426935655853356438829576549 : Int) * 2773002699595862719235044147200000000000000 * 693250674898965679808761036800000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi))))) = N3.frac (-196159989627711426935655853356438829576549) (2773002699595862719235044147200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (147893477311779345025869021184 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((53404927346657153483856436913 : Int) * 147893477311779345025869021184 - (4744292294799371622413852871 : Int) * 1478934773117793450258690211840) * (1478934773117793450258690211840 : Int) = (5962004398663437259717908203 : Int) * 1478934773117793450258690211840 * 147893477311779345025869021184 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo))) = N3.frac (5962004398663437259717908203) (1478934773117793450258690211840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((267024636755246077359368645183 : Int) * 1848668466397241812823362764800 - (59303651774542946710030045733 : Int) * 7394673865588967251293451059200) * (7394673865588967251293451059200 : Int) = (29810029657074290519248462251 : Int) * 7394673865588967251293451059200 * 1848668466397241812823362764800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi))) = N3.frac (29810029657074290519248462251) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (138650134979793135961752207360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (5962004398663437259717908203 : Int) * (138650134979793135961752207360000000000000 : Int) = (558937912368735238699890456771532091797 : Int) * 93750000000 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)))) = N3.frac (558937912368735238699890456771532091797) (138650134979793135961752207360000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (231083558299655226602920345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (29810029657074290519248462251 : Int) * (231083558299655226602920345600000000000000 : Int) = (931563426773634902174156348504000512583 : Int) * 93750000000 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)))) = N3.frac (931563426773634902174156348504000512583) (231083558299655226602920345600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (184866846639724181282336276480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (138650134979793135961752207360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (22184021596766901753880353177600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-13077332643580154776172330533771937208171 : Int) * 138650134979793135961752207360000000000000 + (558937912368735238699890456771532091797 : Int) * 184866846639724181282336276480000000000000) * (22184021596766901753880353177600000000000 : Int) = (-1479849851250620934948697190969187330293 : Int) * 184866846639724181282336276480000000000000 * 138650134979793135961752207360000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo))))) = N3.frac (-1479849851250620934948697190969187330293) (22184021596766901753880353177600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (231083558299655226602920345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-196159989627711426935655853356438829576549 : Int) * 231083558299655226602920345600000000000000 + (931563426773634902174156348504000512583 : Int) * 2773002699595862719235044147200000000000000) * (2773002699595862719235044147200000000000000 : Int) = (-184981228506427808109565977174390823425553 : Int) * 2773002699595862719235044147200000000000000 * 231083558299655226602920345600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi))))) = N3.frac (-184981228506427808109565977174390823425553) (2773002699595862719235044147200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((59303651774542946710030045733 : Int) * 7394673865588967251293451059200 - (115717220840369706419024919773 : Int) * 1848668466397241812823362764800) * (7394673865588967251293451059200 : Int) = (121497386257802080421095263159 : Int) * 1848668466397241812823362764800 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))) = N3.frac (121497386257802080421095263159) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (147893477311779345025869021184 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((4744292294799371622413852871 : Int) * 1478934773117793450258690211840 - (23143444133815578480425291831 : Int) * 147893477311779345025869021184) * (1478934773117793450258690211840 : Int) = (24299478814178137743713236879 : Int) * 147893477311779345025869021184 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))) = N3.frac (24299478814178137743713236879) (1478934773117793450258690211840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (231083558299655226602920345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (121497386257802080421095263159 : Int) * (231083558299655226602920345600000000000000 : Int) = (3796793320515815884406626280245051578947 : Int) * 93750000000 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo)))) = N3.frac (3796793320515815884406626280245051578947) (231083558299655226602920345600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (138650134979793135961752207360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (24299478814178137743713236879 : Int) * (138650134979793135961752207360000000000000 : Int) = (2278076138804900934658937819662536763121 : Int) * 93750000000 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi)))) = N3.frac (2278076138804900934658937819662536763121) (138650134979793135961752207360000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (22184021596766901753880353177600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (231083558299655226602920345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-1479849851250620934948697190969187330293 : Int) * 231083558299655226602920345600000000000000 + (3796793320515815884406626280245051578947 : Int) * 22184021596766901753880353177600000000000) * (2773002699595862719235044147200000000000000 : Int) = (-139419711560137826255707633508207797339261 : Int) * 22184021596766901753880353177600000000000 * 231083558299655226602920345600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))))) = N3.frac (-139419711560137826255707633508207797339261) (2773002699595862719235044147200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (138650134979793135961752207360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (924334233198620906411681382400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-184981228506427808109565977174390823425553 : Int) * 138650134979793135961752207360000000000000 + (2278076138804900934658937819662536763121 : Int) * 2773002699595862719235044147200000000000000) * (924334233198620906411681382400000000000000 : Int) = (-46473235243443263138795740260380029387711 : Int) * 2773002699595862719235044147200000000000000 * 138650134979793135961752207360000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))))) = N3.frac (-46473235243443263138795740260380029387711) (924334233198620906411681382400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (924334233198620906411681382400 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-11213164541920647574376094271801 : Int) * 7394673865588967251293451059200 - (-6446651539318341310750703907153 : Int) * 7394673865588967251293451059200) * (924334233198620906411681382400 : Int) = (-595814125325288282953173795581 : Int) * 7394673865588967251293451059200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo))) = N3.frac (-595814125325288282953173795581) (924334233198620906411681382400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (11554177914982761330146017280 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-11213164537913893971438971811183 : Int) * 11554177914982761330146017280 - (-10072893030211816671825839997 : Int) * 7394673865588967251293451059200) * (7394673865588967251293451059200 : Int) = (-4766512998578331301470434213103 : Int) * 7394673865588967251293451059200 * 11554177914982761330146017280 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi))) = N3.frac (-4766512998578331301470434213103) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (924334233198620906411681382400 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-595814125325288282953173795581 : Int) * (173312668724741419952190259200000000000000 : Int) = (-86934727097354006750077280599719982644571 : Int) * 187500000000 * 924334233198620906411681382400 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)))) = N3.frac (-86934727097354006750077280599719982644571) (173312668724741419952190259200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (462167116599310453205840691200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-4766512998578331301470434213103 : Int) * (462167116599310453205840691200000000000000 : Int) = (-231825938730565774902697283641182974661491 : Int) * 187500000000 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)))) = N3.frac (-231825938730565774902697283641182974661491) (462167116599310453205840691200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 173312668724741419952190259200000000000000 + (-86934727097354006750077280599719982644571 : Int) * 1) * (173312668724741419952190259200000000000000 : Int) = (-86934727097354006750077280599719982644571 : Int) * 1 * 173312668724741419952190259200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo))))) = N3.frac (-86934727097354006750077280599719982644571) (173312668724741419952190259200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (462167116599310453205840691200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (462167116599310453205840691200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 462167116599310453205840691200000000000000 + (-231825938730565774902697283641182974661491 : Int) * 1) * (462167116599310453205840691200000000000000 : Int) = (-231825938730565774902697283641182974661491 : Int) * 1 * 462167116599310453205840691200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi))))) = N3.frac (-231825938730565774902697283641182974661491) (462167116599310453205840691200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (231083558299655226602920345600 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-14544588274059705173400676168719 : Int) * 7394673865588967251293451059200 - (-11213164537913893971438971811183 : Int) * 7394673865588967251293451059200) * (231083558299655226602920345600 : Int) = (-104106991754556600061303261173 : Int) * 7394673865588967251293451059200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo))) = N3.frac (-104106991754556600061303261173) (231083558299655226602920345600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (73946738655889672512934510592 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-14544588263136545065853313708101 : Int) * 7394673865588967251293451059200 - (-11213164541920647574376094271801 : Int) * 7394673865588967251293451059200) * (73946738655889672512934510592 : Int) = (-33314237212158974914772194363 : Int) * 7394673865588967251293451059200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi))) = N3.frac (-33314237212158974914772194363) (73946738655889672512934510592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (231083558299655226602920345600 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (23108355829965522660292034560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-104106991754556600061303261173 : Int) * (23108355829965522660292034560000000000000 : Int) = (-2262864977529128543389013178950814244171 : Int) * 300000000000 * 231083558299655226602920345600 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)))) = N3.frac (-2262864977529128543389013178950814244171) (23108355829965522660292034560000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (73946738655889672512934510592 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (22184021596766901753880353177600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-33314237212158974914772194363 : Int) * (22184021596766901753880353177600000000000 : Int) = (-2172350368692485039363166010803298645903 : Int) * 300000000000 * 73946738655889672512934510592 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)))) = N3.frac (-2172350368692485039363166010803298645903) (22184021596766901753880353177600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (173312668724741419952190259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (23108355829965522660292034560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (346625337449482839904380518400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-86934727097354006750077280599719982644571 : Int) * 23108355829965522660292034560000000000000 + (-2262864977529128543389013178950814244171 : Int) * 173312668724741419952190259200000000000000) * (346625337449482839904380518400000000000000 : Int) = (-207812428857644941650989758883702178951707 : Int) * 173312668724741419952190259200000000000000 * 23108355829965522660292034560000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo))))) = N3.frac (-207812428857644941650989758883702178951707) (346625337449482839904380518400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (462167116599310453205840691200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (22184021596766901753880353177600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-231825938730565774902697283641182974661491 : Int) * 22184021596766901753880353177600000000000 + (-2172350368692485039363166010803298645903 : Int) * 462167116599310453205840691200000000000000) * (2773002699595862719235044147200000000000000 : Int) = (-1662499428469955279336579453197510178706821 : Int) * 462167116599310453205840691200000000000000 * 22184021596766901753880353177600000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi))))) = N3.frac (-1662499428469955279336579453197510178706821) (2773002699595862719235044147200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-17020009823950282061927950003119 : Int) * 7394673865588967251293451059200 - (-14544588263136545065853313708101 : Int) * 7394673865588967251293451059200) * (3697336932794483625646725529600 : Int) = (-1237710780406868498037318147509 : Int) * 7394673865588967251293451059200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo))) = N3.frac (-1237710780406868498037318147509) (3697336932794483625646725529600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-17020009823936181304834011542501 : Int) * 7394673865588967251293451059200 - (-14544588274059705173400676168719 : Int) * 7394673865588967251293451059200) * (3697336932794483625646725529600 : Int) = (-1237710774938238065716667686891 : Int) * 7394673865588967251293451059200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi))) = N3.frac (-1237710774938238065716667686891) (3697336932794483625646725529600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (1848668466397241812823362764800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-1237710780406868498037318147509 : Int) * (1848668466397241812823362764800000000000000 : Int) = (-2759078371057471964363378137408206484801 : Int) * 500000000000 * 3697336932794483625646725529600 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)))) = N3.frac (-2759078371057471964363378137408206484801) (1848668466397241812823362764800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (1848668466397241812823362764800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-1237710774938238065716667686891 : Int) * (1848668466397241812823362764800000000000000 : Int) = (-2759078358866918093480370548045573176799 : Int) * 500000000000 * 3697336932794483625646725529600 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)))) = N3.frac (-2759078358866918093480370548045573176799) (1848668466397241812823362764800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (346625337449482839904380518400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (1848668466397241812823362764800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (1109201079838345087694017658880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-207812428857644941650989758883702178951707 : Int) * 1848668466397241812823362764800000000000000 + (-2759078371057471964363378137408206484801 : Int) * 346625337449482839904380518400000000000000) * (1109201079838345087694017658880000000000000 : Int) = (-666655219367098296461785255310291896536343 : Int) * 346625337449482839904380518400000000000000 * 1848668466397241812823362764800000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo))))) = N3.frac (-666655219367098296461785255310291896536343) (1109201079838345087694017658880000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (1848668466397241812823362764800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (5546005399191725438470088294400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-1662499428469955279336579453197510178706821 : Int) * 1848668466397241812823362764800000000000000 + (-2759078358866918093480370548045573176799 : Int) * 2773002699595862719235044147200000000000000) * (5546005399191725438470088294400000000000000 : Int) = (-3333276092016511312953600018039157076944039 : Int) * 2773002699595862719235044147200000000000000 * 1848668466397241812823362764800000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi))))) = N3.frac (-3333276092016511312953600018039157076944039) (5546005399191725438470088294400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-4742597367969409699324116394791 : Int) * 7394673865588967251293451059200 - (-17020009823936181304834011542501 : Int) * 1848668466397241812823362764800) * (7394673865588967251293451059200 : Int) = (-1950379647941457492462454036663 : Int) * 1848668466397241812823362764800 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo))) = N3.frac (-1950379647941457492462454036663) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-9485194735931769020101263559273 : Int) * 7394673865588967251293451059200 - (-17020009823950282061927950003119 : Int) * 3697336932794483625646725529600) * (7394673865588967251293451059200 : Int) = (-1950379647913255978274577115427 : Int) * 3697336932794483625646725529600 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi))) = N3.frac (-1950379647913255978274577115427) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-1950379647941457492462454036663 : Int) * (1 : Int) = (0 : Int) * 1 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-1950379647913255978274577115427 : Int) * (1 : Int) = (0 : Int) * 1 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (1109201079838345087694017658880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (1109201079838345087694017658880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-666655219367098296461785255310291896536343 : Int) * 1 + (0 : Int) * 1109201079838345087694017658880000000000000) * (1109201079838345087694017658880000000000000 : Int) = (-666655219367098296461785255310291896536343 : Int) * 1109201079838345087694017658880000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo))))) = N3.frac (-666655219367098296461785255310291896536343) (1109201079838345087694017658880000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (5546005399191725438470088294400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (5546005399191725438470088294400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-3333276092016511312953600018039157076944039 : Int) * 1 + (0 : Int) * 5546005399191725438470088294400000000000000) * (5546005399191725438470088294400000000000000 : Int) = (-3333276092016511312953600018039157076944039 : Int) * 5546005399191725438470088294400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi))))) = N3.frac (-3333276092016511312953600018039157076944039) (5546005399191725438470088294400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (147893477311779345025869021184 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-2015010503992219877763550458377 : Int) * 7394673865588967251293451059200 - (115717220840369706419024919773 : Int) * 7394673865588967251293451059200) * (147893477311779345025869021184 : Int) = (-42614554496651791683651507563 : Int) * 7394673865588967251293451059200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))) = N3.frac (-42614554496651791683651507563) (147893477311779345025869021184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (1478934773117793450258690211840 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-2015010503978119120669611997759 : Int) * 1478934773117793450258690211840 - (23143444133815578480425291831 : Int) * 7394673865588967251293451059200) * (3697336932794483625646725529600 : Int) = (-1065363862323598506535869228457 : Int) * 7394673865588967251293451059200 * 1478934773117793450258690211840 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))) = N3.frac (-1065363862323598506535869228457) (3697336932794483625646725529600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (739467386558896725129345105920 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-3469138592387479729614039825037 : Int) * 739467386558896725129345105920 - (-161165268195156709190264386359 : Int) * 7394673865588967251293451059200) * (7394673865588967251293451059200 : Int) = (-1857485910435912637711395961447 : Int) * 7394673865588967251293451059200 * 739467386558896725129345105920 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.lo))) = N3.frac (-1857485910435912637711395961447) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (462167116599310453205840691200 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-3469138591909665354597369364419 : Int) * 462167116599310453205840691200 - (-100728292630468182381992270263 : Int) * 7394673865588967251293451059200) * (7394673865588967251293451059200 : Int) = (-1857485909822174436485493040211 : Int) * 7394673865588967251293451059200 * 462167116599310453205840691200 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.hi))) = N3.frac (-1857485909822174436485493040211) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (147893477311779345025869021184 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-42614554496651791683651507563 : Int) * 7394673865588967251293451059200 + (-1857485910435912637711395961447 : Int) * 147893477311779345025869021184) * (7394673865588967251293451059200 : Int) = (-3988213635268502221893971339597 : Int) * 147893477311779345025869021184 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.lo)))) = N3.frac (-3988213635268502221893971339597) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (3697336932794483625646725529600 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (295786954623558690051738042368 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-1065363862323598506535869228457 : Int) * 7394673865588967251293451059200 + (-1857485909822174436485493040211 : Int) * 3697336932794483625646725529600) * (295786954623558690051738042368 : Int) = (-159528545378774857982289259885 : Int) * 3697336932794483625646725529600 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.hi)))) = N3.frac (-159528545378774857982289259885) (295786954623558690051738042368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (110189227247073758412800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-39297764230740000 : Int) * (157148464642155793327314923 : Int) * (110189227247073758412800000000000000000 : Int) = (-308779165636510977447031217503840866651 : Int) * 33627083510459521 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G016082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-308779165636510977447031217503840866651) (110189227247073758412800000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (881513817976590067302400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-39297764230740000 : Int) * (1257187716482548928405104471 : Int) * (881513817976590067302400000000000000000 : Int) = (-2470233323805680580405001581844832481927 : Int) * 33627083510459521 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G016082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-2470233323805680580405001581844832481927) (881513817976590067302400000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (11554177914982761330146017280 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-10072893030211816671825839997 : Int) * 7394673865588967251293451059200 - (-3469138591909665354597369364419 : Int) * 11554177914982761330146017280) * (7394673865588967251293451059200 : Int) = (-2977512947425897315371168233661 : Int) * 11554177914982761330146017280 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo))) = N3.frac (-2977512947425897315371168233661) (7394673865588967251293451059200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-6446651539318341310750703907153 : Int) * 7394673865588967251293451059200 - (-3469138592387479729614039825037 : Int) * 7394673865588967251293451059200) * (1848668466397241812823362764800 : Int) = (-744378236732715395284166020529 : Int) * 7394673865588967251293451059200 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi))) = N3.frac (-744378236732715395284166020529) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (110189227247073758412800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (225667537402007057229414400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-308779165636510977447031217503840866651 : Int) * 7394673865588967251293451059200 + (-2977512947425897315371168233661 : Int) * 110189227247073758412800000000000000000) * (225667537402007057229414400000000000000000 : Int) = (-723246215214843320781587323391133917166873 : Int) * 110189227247073758412800000000000000000 * 7394673865588967251293451059200 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)))) = N3.frac (-723246215214843320781587323391133917166873) (225667537402007057229414400000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (881513817976590067302400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (1945409805189716010598400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-2470233323805680580405001581844832481927 : Int) * 1848668466397241812823362764800 + (-744378236732715395284166020529 : Int) * 881513817976590067302400000000000000000) * (1945409805189716010598400000000000000000 : Int) = (-6234881162675998067754996356725289316257 : Int) * 881513817976590067302400000000000000000 * 1848668466397241812823362764800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)))) = N3.frac (-6234881162675998067754996356725289316257) (1945409805189716010598400000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (225667537402007057229414400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (225667537402007057229414400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-723246215214843320781587323391133917166873 : Int) * 1 + (0 : Int) * 225667537402007057229414400000000000000000) * (225667537402007057229414400000000000000000 : Int) = (-723246215214843320781587323391133917166873 : Int) * 225667537402007057229414400000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)))) + (0 : Rat)) = N3.frac (-723246215214843320781587323391133917166873) (225667537402007057229414400000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (1945409805189716010598400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (1945409805189716010598400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-6234881162675998067754996356725289316257 : Int) * 1 + (0 : Int) * 1945409805189716010598400000000000000000) * (1945409805189716010598400000000000000000 : Int) = (-6234881162675998067754996356725289316257 : Int) * 1945409805189716010598400000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)))) + (0 : Rat)) = N3.frac (-6234881162675998067754996356725289316257) (1945409805189716010598400000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (7394673865588967251293451059200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (1945409805189716010598400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (225667537402007057229414400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-3988213635268502221893971339597 : Int) * 1945409805189716010598400000000000000000 - (-6234881162675998067754996356725289316257 : Int) * 7394673865588967251293451059200) * (225667537402007057229414400000000000000000 : Int) = (601535593676919003951194221557471207170187 : Int) * 7394673865588967251293451059200 * 1945409805189716010598400000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.lo)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)))) + (0 : Rat))) = N3.frac (601535593676919003951194221557471207170187) (225667537402007057229414400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (295786954623558690051738042368 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (225667537402007057229414400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (28208442175250882153676800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-159528545378774857982289259885 : Int) * 225667537402007057229414400000000000000000 - (-723246215214843320781587323391133917166873 : Int) * 295786954623558690051738042368) * (28208442175250882153676800000000000000000 : Int) = (75191949255716760581260001814863877097031 : Int) * 295786954623558690051738042368 * 225667537402007057229414400000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.hi)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)))) + (0 : Rat))) = N3.frac (75191949255716760581260001814863877097031) (28208442175250882153676800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (2773002699595862719235044147200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (1386501349797931359617522073600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-139419711560137826255707633508207797339261 : Int) * (1386501349797931359617522073600000000000000 : Int) = (-139419711560137826255707633508207797339261 : Int) * 1 * 2773002699595862719235044147200000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo)))))) = N3.frac (-139419711560137826255707633508207797339261) (1386501349797931359617522073600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (924334233198620906411681382400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (462167116599310453205840691200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-46473235243443263138795740260380029387711 : Int) * (462167116599310453205840691200000000000000 : Int) = (-46473235243443263138795740260380029387711 : Int) * 1 * 924334233198620906411681382400000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi)))))) = N3.frac (-46473235243443263138795740260380029387711) (462167116599310453205840691200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (225667537402007057229414400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (462167116599310453205840691200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (1992099640514269194852761600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((601535593676919003951194221557471207170187 : Int) * 462167116599310453205840691200000000000000 - (-46473235243443263138795740260380029387711 : Int) * 225667537402007057229414400000000000000000) * (1992099640514269194852761600000000000000000 : Int) = (5510422978852471479443282353491728714104543 : Int) * 225667537402007057229414400000000000000000 * 462167116599310453205840691200000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.lo)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))))))) = N3.frac (5510422978852471479443282353491728714104543) (1992099640514269194852761600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (28208442175250882153676800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (1386501349797931359617522073600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (173312668724741419952190259200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((75191949255716760581260001814863877097031 : Int) * 1386501349797931359617522073600000000000000 - (-139419711560137826255707633508207797339261 : Int) * 28208442175250882153676800000000000000000) * (173312668724741419952190259200000000000000000 : Int) = (479406800172141005293224905339049635551566089 : Int) * 28208442175250882153676800000000000000000 * 1386501349797931359617522073600000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.hi)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))))))) = N3.frac (479406800172141005293224905339049635551566089) (173312668724741419952190259200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (1992099640514269194852761600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (5546005399191725438470088294400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (693250674898965679808761036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((5510422978852471479443282353491728714104543 : Int) * 5546005399191725438470088294400000000000000 - (-3333276092016511312953600018039157076944039 : Int) * 1992099640514269194852761600000000000000000) * (693250674898965679808761036800000000000000000 : Int) = (2334286708142723988965462261270016227126385839 : Int) * 1992099640514269194852761600000000000000000 * 5546005399191725438470088294400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.lo)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)))))) = N3.frac (2334286708142723988965462261270016227126385839) (693250674898965679808761036800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (173312668724741419952190259200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (1109201079838345087694017658880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (7968398562057076779411046400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((479406800172141005293224905339049635551566089 : Int) * 1109201079838345087694017658880000000000000 - (-666655219367098296461785255310291896536343 : Int) * 173312668724741419952190259200000000000000000) * (7968398562057076779411046400000000000000000 : Int) = (26830881756241384557028912711783114684384813 : Int) * 173312668724741419952190259200000000000000000 * 1109201079838345087694017658880000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.hi)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)))))) = N3.frac (26830881756241384557028912711783114684384813) (7968398562057076779411046400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (1512778809 : Int) * (4294967296 : Int) = (1512778809 : Int) * 1 * 8589934592 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G016082FS48.d.lo) = N3.frac (1512778809) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (96817844213 : Int) * (274877906944 : Int) = (96817844213 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G016082FS48.d.hi) = N3.frac (96817844213) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (693250674898965679808761036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (693250674898965679808761036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((2334286708142723988965462261270016227126385839 : Int) * 274877906944 - (96817844213 : Int) * 693250674898965679808761036800000000000000000) * (693250674898965679808761036800000000000000000 : Int) = (2090109078193733159448917113295016227126385839 : Int) * 693250674898965679808761036800000000000000000 * 274877906944 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.lo)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G016082FS48.d.hi)) = N3.frac (2090109078193733159448917113295016227126385839) (693250674898965679808761036800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (7968398562057076779411046400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (7968398562057076779411046400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((26830881756241384557028912711783114684384813 : Int) * 4294967296 - (1512778809 : Int) * 7968398562057076779411046400000000000000000) * (7968398562057076779411046400000000000000000 : Int) = (24024242344208474586210127111783114684384813 : Int) * 7968398562057076779411046400000000000000000 * 4294967296 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.hi)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G016082FS48.d.lo)) = N3.frac (24024242344208474586210127111783114684384813) (7968398562057076779411046400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G016082D.lo = N3.frac (2090109078193733159448917113295016227126385839) (693250674898965679808761036800000000000000000) := by simp only [q11EdgeS005G016082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G016082D.hi = N3.frac (24024242344208474586210127111783114684384813) (7968398562057076779411046400000000000000000) := by simp only [q11EdgeS005G016082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (693250674898965679808761036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (693250674898965679808761036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (2090109078193733159448917113295016227126385839 : Int) * 693250674898965679808761036800000000000000000 = (2090109078193733159448917113295016227126385839 : Int) * 693250674898965679808761036800000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.lo)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G016082FS48.d.hi)) = q11EdgeS005G016082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (7968398562057076779411046400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (7968398562057076779411046400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (24024242344208474586210127111783114684384813 : Int) * 7968398562057076779411046400000000000000000 = (24024242344208474586210127111783114684384813 : Int) * 7968398562057076779411046400000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E2.l.hi) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E2.a.hi)))) - (((q11EdgeS005G016082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * q11EdgeS005G016082E0.l.lo) + (q11EdgeS005G016082Yp * q11EdgeS005G016082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 0 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 5 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 6 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 7 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082PE.getD 8 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 0 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 1 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 2 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 4 dflt).l.hi) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G016082Xp * (q11EdgeS005G016082FE.getD 3 dflt).l.lo) + (q11EdgeS005G016082Yp * (q11EdgeS005G016082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G016082FS48.d.lo)) = q11EdgeS005G016082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G016082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G016082C q11LiteralS005G016082S = q11EdgeS005G016082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G016082C q11LiteralS005G016082S q11EdgeS005G016082X q11EdgeS005G016082Y q11EdgeS005G016082PE q11EdgeS005G016082FE q11EdgeS005G016082E0 q11EdgeS005G016082E2 q11LiteralS005G016082FS48 q11EdgeS005G016082W
    q11EdgeS005G016082X_exact q11EdgeS005G016082Y_exact q11EdgeS005G016082PE_exact q11EdgeS005G016082FE_exact q11EdgeS005G016082E0_exact q11EdgeS005G016082E2_exact q11LiteralS005G016082FS48_exact q11EdgeS005G016082WCore_exact
theorem q11EdgeS005G016082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G016082C q11LiteralS005G016082S = (q11EdgeS005G016082W, q11EdgeS005G016082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G016082C q11LiteralS005G016082S q11EdgeS005G016082X q11EdgeS005G016082Y q11EdgeS005G016082Xp q11EdgeS005G016082Yp q11EdgeS005G016082PE q11EdgeS005G016082FE q11EdgeS005G016082E0 q11EdgeS005G016082E2 q11LiteralS005G016082FS48 q11EdgeS005G016082W q11EdgeS005G016082D
    q11EdgeS005G016082X_exact q11EdgeS005G016082Y_exact q11EdgeS005G016082Xp_exact q11EdgeS005G016082Yp_exact q11EdgeS005G016082PE_exact q11EdgeS005G016082FE_exact q11EdgeS005G016082E0_exact q11EdgeS005G016082E2_exact q11LiteralS005G016082FS48_exact q11EdgeS005G016082WCore_exact q11EdgeS005G016082DCore_exact
def q11EdgeS005G016082TAtanMagnitude : Rat := ((153711039 : Rat) / 100000000)
def q11EdgeS005G016082TAtanReduced : Rat := ((100000000 : Rat) / 153711039)
def q11EdgeS005G016082TAtanRatio : Rat := ((-61133117 : Rat) / 914844156)
def q11EdgeS005G016082TAtanDown : Rat := ((-36736624781 : Rat) / 549755813888)
def q11EdgeS005G016082TAtanUp : Rat := ((-73473249561 : Rat) / 1099511627776)
def q11EdgeS005G016082TAtanIndex : Nat := 3
theorem q11EdgeS005G016082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G016082T = q11EdgeS005G016082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G016082T = N3.frac (153711039) (100000000) := by simp only [q11LiteralS005G016082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (100000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 100000000 ≤ (153711039 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G016082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082TAtanMagnitude = N3.frac (153711039) (100000000) := by simp only [q11EdgeS005G016082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (153711039 : Int) * 100000000 = (153711039 : Int) * 100000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G016082T = q11EdgeS005G016082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G016082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082TAtanMagnitude = q11EdgeS005G016082TAtanReduced := by
  have hBridge1 : q11EdgeS005G016082TAtanMagnitude = N3.frac (153711039) (100000000) := by simp only [q11EdgeS005G016082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G016082TAtanReduced = N3.frac (100000000) (153711039) := by simp only [q11EdgeS005G016082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (100000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 100000000 < (153711039 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G016082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (153711039 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (153711039 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 100000000 * (153711039 : Int) = (100000000 : Int) * 1 * (153711039 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G016082TAtanMagnitude) = N3.frac (100000000) (153711039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G016082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G016082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G016082TAtanMagnitude) = N3.frac (100000000) (153711039) := hBridge14.trans hBridge13
  have hInt16 : (153711039 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (153711039 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (100000000 : Int) * 153711039 = (100000000 : Int) * 153711039 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G016082TAtanMagnitude) = q11EdgeS005G016082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G016082TAtanIndex_exact : atIdx q11EdgeS005G016082TAtanReduced = q11EdgeS005G016082TAtanIndex := by
  have hBridge1 : q11EdgeS005G016082TAtanReduced = N3.frac (100000000) (153711039) := by simp only [q11EdgeS005G016082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (153711039 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 153711039 ≤ (100000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (153711039 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 153711039 ≤ (100000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (153711039 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 153711039 ≤ (100000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G016082TAtanIndex]
theorem q11EdgeS005G016082TAtanRatio_exact : (q11EdgeS005G016082TAtanReduced - (q11EdgeS005G016082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082TAtanReduced * ((q11EdgeS005G016082TAtanIndex : Rat) / 4)) = q11EdgeS005G016082TAtanRatio := by
  have hBridge1 : q11EdgeS005G016082TAtanReduced = N3.frac (100000000) (153711039) := by simp only [q11EdgeS005G016082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G016082TAtanRatio = N3.frac (-61133117) (914844156) := by simp only [q11EdgeS005G016082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G016082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G016082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G016082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G016082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (153711039 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (614844156 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((100000000 : Int) * 4 - (3 : Int) * 153711039) * (614844156 : Int) = (-61133117 : Int) * 153711039 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G016082TAtanReduced - ((q11EdgeS005G016082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-61133117) (614844156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (153711039 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51237013 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (100000000 : Int) * (3 : Int) * (51237013 : Int) = (25000000 : Int) * 153711039 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G016082TAtanReduced * ((q11EdgeS005G016082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (25000000) (51237013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51237013 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (51237013 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51237013 + (25000000 : Int) * 1) * (51237013 : Int) = (76237013 : Int) * 1 * 51237013 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G016082TAtanReduced * ((q11EdgeS005G016082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (76237013) (51237013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (614844156 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51237013 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (914844156 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (76237013 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-61133117 : Int) * 51237013 * (914844156 : Int) = (-61133117 : Int) * 614844156 * (76237013 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G016082TAtanReduced - ((q11EdgeS005G016082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082TAtanReduced * ((q11EdgeS005G016082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-61133117) (914844156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (914844156 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (914844156 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-61133117 : Int) * 914844156 = (-61133117 : Int) * 914844156 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082TAtanReduced - ((q11EdgeS005G016082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082TAtanReduced * ((q11EdgeS005G016082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082TAtanDown_exact : rdn q11EdgeS005G016082TAtanRatio = q11EdgeS005G016082TAtanDown := by
  have hBridge1 : q11EdgeS005G016082TAtanRatio = N3.frac (-61133117) (914844156) := by simp only [q11EdgeS005G016082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (914844156 : Nat) := by decide +kernel
  have hInt3 : (-73473249562 : Int) * 914844156 ≤ (-61133117 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-61133117 : Int) * 1099511627776 < ((-73473249562 : Int)+1) * 914844156 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G016082TAtanRatio * (1099511627776 : Rat)⌋ = (-73473249562 : Int) := N3.floor_mul (-73473249562 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G016082TAtanRatio) = N3.frac (-73473249562) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-73473249562 : Int) * 549755813888 = (-36736624781 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G016082TAtanRatio) = q11EdgeS005G016082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G016082TAtanUp_exact : rup q11EdgeS005G016082TAtanRatio = q11EdgeS005G016082TAtanUp := by
  have hBridge1 : q11EdgeS005G016082TAtanRatio = N3.frac (-61133117) (914844156) := by simp only [q11EdgeS005G016082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G016082TAtanRatio) = N3.frac (61133117) (914844156) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-61133117) (914844156))
  have hInt3 : 0 < (914844156 : Nat) := by decide +kernel
  have hInt4 : (73473249561 : Int) * 914844156 ≤ (61133117 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (61133117 : Int) * 1099511627776 < ((73473249561 : Int)+1) * 914844156 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G016082TAtanRatio) * (1099511627776 : Rat)⌋ = (73473249561 : Int) := N3.floor_mul (73473249561 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G016082TAtanRatio) = N3.frac (-73473249561) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082TAtanUp = N3.frac (-73473249561) (1099511627776) := by simp only [q11EdgeS005G016082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-73473249561 : Int) * 1099511627776 = (-73473249561 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G016082TAtanRatio) = q11EdgeS005G016082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G016082TAtanH0 : Rat := ((8724817767212346382719890460284745839681451210636829350713875771605740340960996876952356173419722564945251743030311909037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G016082TAtanH1 : Rat := ((9611235155903451249235576040756902558482596655595101133545147243389509094880520823284857422066843 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G016082TAtanH2 : Rat := ((19070830510568888221689614358599357211371040103334077577722676623611706717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G016082TAtanH3 : Rat := ((9011748950715871257444503469701067162628836371119 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G016082TAtanH4 : Rat := ((3312399787537530380760335 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G016082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082TAtanP1 : Rat := ((1349579600299983297961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G016082TAtanP2 : Rat := ((1821365097545862678627764370255558106757521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G016082TAtanP3 : Rat := ((2458077180346285444230253141489330233184245101427390469720714681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G016082TAtanP4 : Rat := ((3317370818558249870513041822165994976802550272929972067241841772583028500604290065441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G016082TAtanP5 : Rat := ((4477055983356671275657728716482858127270471121848911252108451605840711118545328584110370418856059691865801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G016082TAtanP6 : Rat := ((6042143424539145096577009434322211478067614829978273106238471156194559802643220103790948963263424995994148694574980429408931761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G016082TAtanH6_exact : hsum (-q11EdgeS005G016082TAtanDown ^ 2) 6 0 = q11EdgeS005G016082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G016082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G016082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G016082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G016082TAtanH5_exact : hsum (-q11EdgeS005G016082TAtanDown ^ 2) 5 1 = q11EdgeS005G016082TAtanH5 := by
  have hBridge1 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (-1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-1349579600299983297961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH6)) = q11EdgeS005G016082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G016082TAtanDown ^ 2) 5 0 q11EdgeS005G016082TAtanH6 q11EdgeS005G016082TAtanH5
    q11EdgeS005G016082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_fd9af6ce2a35eb64 : q11EdgeS005G016082TAtanH4 = N3.frac (3312399787537530380760335) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanH4_exact : hsum (-q11EdgeS005G016082TAtanDown ^ 2) 4 2 = q11EdgeS005G016082TAtanH4 := by
  have hBridge1 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (-1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-1349579600299983297961 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1349579600299983297961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH5) = N3.frac (-1349579600299983297961) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1349579600299983297961 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312399787537530380760335 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH5)) = N3.frac (3312399787537530380760335) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082TAtanH4 = N3.frac (3312399787537530380760335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd9af6ce2a35eb64
  have hInt23 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (3312399787537530380760335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312399787537530380760335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH5)) = q11EdgeS005G016082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G016082TAtanDown ^ 2) 4 1 q11EdgeS005G016082TAtanH5 q11EdgeS005G016082TAtanH4
    q11EdgeS005G016082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_a4fca133808039b0 : q11EdgeS005G016082TAtanH3 = N3.frac (9011748950715871257444503469701067162628836371119) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanH3_exact : hsum (-q11EdgeS005G016082TAtanDown ^ 2) 3 3 = q11EdgeS005G016082TAtanH3 := by
  have hBridge1 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (-1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082TAtanH4 = N3.frac (3312399787537530380760335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd9af6ce2a35eb64
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-1349579600299983297961 : Int) * (3312399787537530380760335 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4470347181298649848685204675847717356035176935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH4) = N3.frac (-4470347181298649848685204675847717356035176935) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4470347181298649848685204675847717356035176935 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9011748950715871257444503469701067162628836371119 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH4)) = N3.frac (9011748950715871257444503469701067162628836371119) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082TAtanH3 = N3.frac (9011748950715871257444503469701067162628836371119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a4fca133808039b0
  have hInt23 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (9011748950715871257444503469701067162628836371119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9011748950715871257444503469701067162628836371119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH4)) = q11EdgeS005G016082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G016082TAtanDown ^ 2) 3 2 q11EdgeS005G016082TAtanH4 q11EdgeS005G016082TAtanH3
    q11EdgeS005G016082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_c8d72d14b27c2ec5 : q11EdgeS005G016082TAtanH2 = N3.frac (19070830510568888221689614358599357211371040103334077577722676623611706717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanH2_exact : hsum (-q11EdgeS005G016082TAtanDown ^ 2) 2 4 = q11EdgeS005G016082TAtanH2 := by
  have hBridge1 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (-1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082TAtanH3 = N3.frac (9011748950715871257444503469701067162628836371119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a4fca133808039b0
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-1349579600299983297961 : Int) * (9011748950715871257444503469701067162628836371119 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12162072546910919415905778326511468564686793504446790637568104951988359 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH3) = N3.frac (-12162072546910919415905778326511468564686793504446790637568104951988359) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12162072546910919415905778326511468564686793504446790637568104951988359 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19070830510568888221689614358599357211371040103334077577722676623611706717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH3)) = N3.frac (19070830510568888221689614358599357211371040103334077577722676623611706717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082TAtanH2 = N3.frac (19070830510568888221689614358599357211371040103334077577722676623611706717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8d72d14b27c2ec5
  have hInt23 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (19070830510568888221689614358599357211371040103334077577722676623611706717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19070830510568888221689614358599357211371040103334077577722676623611706717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH3)) = q11EdgeS005G016082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G016082TAtanDown ^ 2) 2 3 q11EdgeS005G016082TAtanH3 q11EdgeS005G016082TAtanH2
    q11EdgeS005G016082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_3a7dc8060e7cd63f : q11EdgeS005G016082TAtanH1 = N3.frac (9611235155903451249235576040756902558482596655595101133545147243389509094880520823284857422066843) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanH1_exact : hsum (-q11EdgeS005G016082TAtanDown ^ 2) 1 5 = q11EdgeS005G016082TAtanH1 := by
  have hBridge1 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (-1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082TAtanH2 = N3.frac (19070830510568888221689614358599357211371040103334077577722676623611706717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8d72d14b27c2ec5
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-1349579600299983297961 : Int) * (19070830510568888221689614358599357211371040103334077577722676623611706717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-25737603817842286570088297625256396072574138631203355864356885652146308543853533264053556104037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH2) = N3.frac (-25737603817842286570088297625256396072574138631203355864356885652146308543853533264053556104037) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-25737603817842286570088297625256396072574138631203355864356885652146308543853533264053556104037 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9611235155903451249235576040756902558482596655595101133545147243389509094880520823284857422066843 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH2)) = N3.frac (9611235155903451249235576040756902558482596655595101133545147243389509094880520823284857422066843) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082TAtanH1 = N3.frac (9611235155903451249235576040756902558482596655595101133545147243389509094880520823284857422066843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3a7dc8060e7cd63f
  have hInt23 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (9611235155903451249235576040756902558482596655595101133545147243389509094880520823284857422066843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9611235155903451249235576040756902558482596655595101133545147243389509094880520823284857422066843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH2)) = q11EdgeS005G016082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G016082TAtanDown ^ 2) 1 4 q11EdgeS005G016082TAtanH2 q11EdgeS005G016082TAtanH1
    q11EdgeS005G016082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_87fc6316d9f31564 : q11EdgeS005G016082TAtanH0 = N3.frac (8724817767212346382719890460284745839681451210636829350713875771605740340960996876952356173419722564945251743030311909037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanH0_exact : hsum (-q11EdgeS005G016082TAtanDown ^ 2) 0 6 = q11EdgeS005G016082TAtanH0 := by
  have hBridge1 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (-1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082TAtanH1 = N3.frac (9611235155903451249235576040756902558482596655595101133545147243389509094880520823284857422066843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3a7dc8060e7cd63f
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-1349579600299983297961 : Int) * (9611235155903451249235576040756902558482596655595101133545147243389509094880520823284857422066843 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12971126900093327395109472323101957733031769981588102370337773719790919086224548234871511263556327560026080100127607123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH1) = N3.frac (-12971126900093327395109472323101957733031769981588102370337773719790919086224548234871511263556327560026080100127607123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12971126900093327395109472323101957733031769981588102370337773719790919086224548234871511263556327560026080100127607123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8724817767212346382719890460284745839681451210636829350713875771605740340960996876952356173419722564945251743030311909037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH1)) = N3.frac (8724817767212346382719890460284745839681451210636829350713875771605740340960996876952356173419722564945251743030311909037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082TAtanH0 = N3.frac (8724817767212346382719890460284745839681451210636829350713875771605740340960996876952356173419722564945251743030311909037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87fc6316d9f31564
  have hInt23 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8724817767212346382719890460284745839681451210636829350713875771605740340960996876952356173419722564945251743030311909037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8724817767212346382719890460284745839681451210636829350713875771605740340960996876952356173419722564945251743030311909037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G016082TAtanDown ^ 2)) * q11EdgeS005G016082TAtanH1)) = q11EdgeS005G016082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G016082TAtanDown ^ 2) 0 5 q11EdgeS005G016082TAtanH1 q11EdgeS005G016082TAtanH0
    q11EdgeS005G016082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G016082TAtanP0_exact : (q11EdgeS005G016082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G016082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_420c8adf653b2b3c : q11EdgeS005G016082TAtanP1 = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanP1_exact : (q11EdgeS005G016082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082TAtanP1 := by
  have hBridge1 : q11EdgeS005G016082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge9 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (1349579600299983297961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G016082TAtanP0 * (q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G016082TAtanP1 = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_420c8adf653b2b3c
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1349579600299983297961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1349579600299983297961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082TAtanP0 * (q11EdgeS005G016082TAtanDown ^ 2)) = q11EdgeS005G016082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082TAtanDown ^ 2) 0 q11EdgeS005G016082TAtanP0 q11EdgeS005G016082TAtanP1 q11EdgeS005G016082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_936730ae7fcd1657 : q11EdgeS005G016082TAtanP2 = N3.frac (1821365097545862678627764370255558106757521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanP2_exact : (q11EdgeS005G016082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082TAtanP2 := by
  have hBridge1 : q11EdgeS005G016082TAtanP1 = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_420c8adf653b2b3c
  have hBridge2 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge9 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1349579600299983297961 : Int) * (1349579600299983297961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1821365097545862678627764370255558106757521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G016082TAtanP1 * (q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (1821365097545862678627764370255558106757521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G016082TAtanP2 = N3.frac (1821365097545862678627764370255558106757521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_936730ae7fcd1657
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1821365097545862678627764370255558106757521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1821365097545862678627764370255558106757521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082TAtanP1 * (q11EdgeS005G016082TAtanDown ^ 2)) = q11EdgeS005G016082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082TAtanDown ^ 2) 1 q11EdgeS005G016082TAtanP1 q11EdgeS005G016082TAtanP2 q11EdgeS005G016082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_9dfb47b1f33f4a4d : q11EdgeS005G016082TAtanP3 = N3.frac (2458077180346285444230253141489330233184245101427390469720714681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanP3_exact : (q11EdgeS005G016082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082TAtanP3 := by
  have hBridge1 : q11EdgeS005G016082TAtanP2 = N3.frac (1821365097545862678627764370255558106757521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_936730ae7fcd1657
  have hBridge2 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge9 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1821365097545862678627764370255558106757521 : Int) * (1349579600299983297961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2458077180346285444230253141489330233184245101427390469720714681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G016082TAtanP2 * (q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (2458077180346285444230253141489330233184245101427390469720714681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G016082TAtanP3 = N3.frac (2458077180346285444230253141489330233184245101427390469720714681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9dfb47b1f33f4a4d
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2458077180346285444230253141489330233184245101427390469720714681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2458077180346285444230253141489330233184245101427390469720714681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082TAtanP2 * (q11EdgeS005G016082TAtanDown ^ 2)) = q11EdgeS005G016082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082TAtanDown ^ 2) 2 q11EdgeS005G016082TAtanP2 q11EdgeS005G016082TAtanP3 q11EdgeS005G016082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_0b9e9cc8982f86bf : q11EdgeS005G016082TAtanP4 = N3.frac (3317370818558249870513041822165994976802550272929972067241841772583028500604290065441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanP4_exact : (q11EdgeS005G016082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082TAtanP4 := by
  have hBridge1 : q11EdgeS005G016082TAtanP3 = N3.frac (2458077180346285444230253141489330233184245101427390469720714681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9dfb47b1f33f4a4d
  have hBridge2 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge9 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2458077180346285444230253141489330233184245101427390469720714681 : Int) * (1349579600299983297961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3317370818558249870513041822165994976802550272929972067241841772583028500604290065441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G016082TAtanP3 * (q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (3317370818558249870513041822165994976802550272929972067241841772583028500604290065441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G016082TAtanP4 = N3.frac (3317370818558249870513041822165994976802550272929972067241841772583028500604290065441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b9e9cc8982f86bf
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3317370818558249870513041822165994976802550272929972067241841772583028500604290065441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3317370818558249870513041822165994976802550272929972067241841772583028500604290065441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082TAtanP3 * (q11EdgeS005G016082TAtanDown ^ 2)) = q11EdgeS005G016082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082TAtanDown ^ 2) 3 q11EdgeS005G016082TAtanP3 q11EdgeS005G016082TAtanP4 q11EdgeS005G016082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_10e62eeb0835a61c : q11EdgeS005G016082TAtanP5 = N3.frac (4477055983356671275657728716482858127270471121848911252108451605840711118545328584110370418856059691865801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanP5_exact : (q11EdgeS005G016082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082TAtanP5 := by
  have hBridge1 : q11EdgeS005G016082TAtanP4 = N3.frac (3317370818558249870513041822165994976802550272929972067241841772583028500604290065441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b9e9cc8982f86bf
  have hBridge2 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge9 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3317370818558249870513041822165994976802550272929972067241841772583028500604290065441 : Int) * (1349579600299983297961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4477055983356671275657728716482858127270471121848911252108451605840711118545328584110370418856059691865801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G016082TAtanP4 * (q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (4477055983356671275657728716482858127270471121848911252108451605840711118545328584110370418856059691865801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G016082TAtanP5 = N3.frac (4477055983356671275657728716482858127270471121848911252108451605840711118545328584110370418856059691865801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_10e62eeb0835a61c
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4477055983356671275657728716482858127270471121848911252108451605840711118545328584110370418856059691865801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4477055983356671275657728716482858127270471121848911252108451605840711118545328584110370418856059691865801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082TAtanP4 * (q11EdgeS005G016082TAtanDown ^ 2)) = q11EdgeS005G016082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082TAtanDown ^ 2) 4 q11EdgeS005G016082TAtanP4 q11EdgeS005G016082TAtanP5 q11EdgeS005G016082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_57c4ab0a47056244 : q11EdgeS005G016082TAtanP6 = N3.frac (6042143424539145096577009434322211478067614829978273106238471156194559802643220103790948963263424995994148694574980429408931761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanP6_exact : (q11EdgeS005G016082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082TAtanP6 := by
  have hBridge1 : q11EdgeS005G016082TAtanP5 = N3.frac (4477055983356671275657728716482858127270471121848911252108451605840711118545328584110370418856059691865801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_10e62eeb0835a61c
  have hBridge2 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-36736624781 : Int) * (-36736624781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1349579600299983297961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G016082TAtanDown ^ 2) = (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanDown) := pow_two q11EdgeS005G016082TAtanDown
  have hBridge9 : (q11EdgeS005G016082TAtanDown ^ 2) = N3.frac (1349579600299983297961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (4477055983356671275657728716482858127270471121848911252108451605840711118545328584110370418856059691865801 : Int) * (1349579600299983297961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6042143424539145096577009434322211478067614829978273106238471156194559802643220103790948963263424995994148694574980429408931761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G016082TAtanP5 * (q11EdgeS005G016082TAtanDown ^ 2)) = N3.frac (6042143424539145096577009434322211478067614829978273106238471156194559802643220103790948963263424995994148694574980429408931761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G016082TAtanP6 = N3.frac (6042143424539145096577009434322211478067614829978273106238471156194559802643220103790948963263424995994148694574980429408931761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57c4ab0a47056244
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6042143424539145096577009434322211478067614829978273106238471156194559802643220103790948963263424995994148694574980429408931761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6042143424539145096577009434322211478067614829978273106238471156194559802643220103790948963263424995994148694574980429408931761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082TAtanP5 * (q11EdgeS005G016082TAtanDown ^ 2)) = q11EdgeS005G016082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082TAtanDown ^ 2) 5 q11EdgeS005G016082TAtanP5 q11EdgeS005G016082TAtanP6 q11EdgeS005G016082TAtanP5_exact hBridge19
def q11EdgeS005G016082TAtanSeries : QI := ⟨((-1259327338105906706256896503675841040604489472640004226010903186644560455472567427199243053355297301504027297087270581824010434185236732556169315914347186149 : Rat) / (45045 * 2 ^ 507)), ((-1259327338088739742793256353102780483306684343446148676810842368831056830129265267424100281849644752911471303647562843934375062360570331370521498377845471259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G016082TAtanShifted : QI := ⟨((1038155107411681366995081200305840603388328327723070615597929929630862200852684434310828214025514820242813065055289905945319698129696912145187399723929031055449597888368427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1038155107413318536211476934635488031542916300156183355855950849798489238528915183614041022243861488958682945427073805542751803025531045478457465224722842763313516144292053 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G016082TAtanPositive : QI := ⟨((1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G016082TAtanValue : QI := ⟨((546468027055 : Rat) / 549755813888), ((34154251691 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_0a50eac85f8972eb : q11EdgeS005G016082TAtanSeries.lo = N3.frac (-1259327338105906706256896503675841040604489472640004226010903186644560455472567427199243053355297301504027297087270581824010434185236732556169315914347186149) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_2e3d3f8322040f59 : q11EdgeS005G016082TAtanSeries.hi = N3.frac (-1259327338088739742793256353102780483306684343446148676810842368831056830129265267424100281849644752911471303647562843934375062360570331370521498377845471259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G016082TAtanSeries_exact : atser q11EdgeS005G016082TAtanRatio = q11EdgeS005G016082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G016082TAtanRatio q11EdgeS005G016082TAtanDown q11EdgeS005G016082TAtanUp q11EdgeS005G016082TAtanH0 q11EdgeS005G016082TAtanP6 q11EdgeS005G016082TAtanSeries
    q11EdgeS005G016082TAtanDown_exact q11EdgeS005G016082TAtanUp_exact q11EdgeS005G016082TAtanH0_exact q11EdgeS005G016082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G016082TAtanSeries.lo = N3.frac (-1259327338105906706256896503675841040604489472640004226010903186644560455472567427199243053355297301504027297087270581824010434185236732556169315914347186149) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a50eac85f8972eb
      have hBridge3 : q11EdgeS005G016082TAtanSeries.hi = N3.frac (-1259327338088739742793256353102780483306684343446148676810842368831056830129265267424100281849644752911471303647562843934375062360570331370521498377845471259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e3d3f8322040f59
      have hBridge4 : q11EdgeS005G016082TAtanDown = N3.frac (-36736624781) (549755813888) := by simp only [q11EdgeS005G016082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G016082TAtanUp = N3.frac (-73473249561) (1099511627776) := by simp only [q11EdgeS005G016082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G016082TAtanH0 = N3.frac (8724817767212346382719890460284745839681451210636829350713875771605740340960996876952356173419722564945251743030311909037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87fc6316d9f31564
      have hBridge7 : q11EdgeS005G016082TAtanP6 = N3.frac (6042143424539145096577009434322211478067614829978273106238471156194559802643220103790948963263424995994148694574980429408931761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57c4ab0a47056244
      have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-36736624781 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
      have hBridge11 : q11EdgeS005G016082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G016082TAtanDown) = N3.frac (36736624781) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-36736624781) (549755813888))
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt16 : (-36736624781 : Int) * (8724817767212346382719890460284745839681451210636829350713875771605740340960996876952356173419722564945251743030311909037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-320520356596682173412583238064902090330328253690723395916703508711726936771599147224311535556789313493512617091290800511688072045897 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanH0) = N3.frac (-320520356596682173412583238064902090330328253690723395916703508711726936771599147224311535556789313493512617091290800511688072045897) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (36736624781 : Int) * (6042143424539145096577009434322211478067614829978273106238471156194559802643220103790948963263424995994148694574980429408931761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (221967955860280961259465603059792146123901376956542929486226065172210787303169388966563967727329397338773468664122026305614183713890569341 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G016082TAtanDown) * q11EdgeS005G016082TAtanP6) = N3.frac (221967955860280961259465603059792146123901376956542929486226065172210787303169388966563967727329397338773468664122026305614183713890569341) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (221967955860280961259465603059792146123901376956542929486226065172210787303169388966563967727329397338773468664122026305614183713890569341 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (221967955860280961259465603059792146123901376956542929486226065172210787303169388966563967727329397338773468664122026305614183713890569341 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G016082TAtanDown) * q11EdgeS005G016082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (221967955860280961259465603059792146123901376956542929486226065172210787303169388966563967727329397338773468664122026305614183713890569341) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt34 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt36 : ((-320520356596682173412583238064902090330328253690723395916703508711726936771599147224311535556789313493512617091290800511688072045897 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (221967955860280961259465603059792146123901376956542929486226065172210787303169388966563967727329397338773468664122026305614183713890569341 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1259327338105906706256896503675841040604489472640004226010903186644560455472567427199243053355297301504027297087270581824010434185236732556169315914347186149 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanH0) - (((-q11EdgeS005G016082TAtanDown) * q11EdgeS005G016082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-1259327338105906706256896503675841040604489472640004226010903186644560455472567427199243053355297301504027297087270581824010434185236732556169315914347186149) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt39 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt41 : ((-320520356596682173412583238064902090330328253690723395916703508711726936771599147224311535556789313493512617091290800511688072045897 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (221967955860280961259465603059792146123901376956542929486226065172210787303169388966563967727329397338773468664122026305614183713890569341 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1259327338105905168018962391928779512507860268280431587374360877802059115925935783778487042391431763215730946694547024123872591819594434649876178652701653019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanH0) + (((-q11EdgeS005G016082TAtanDown) * q11EdgeS005G016082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-1259327338105905168018962391928779512507860268280431587374360877802059115925935783778487042391431763215730946694547024123872591819594434649876178652701653019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-73473249561 : Int) * 549755813888 - (-36736624781 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have hBridge47 : (q11EdgeS005G016082TAtanUp - q11EdgeS005G016082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt51 : ((-1259327338105905168018962391928779512507860268280431587374360877802059115925935783778487042391431763215730946694547024123872591819594434649876178652701653019 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1259327338088739742793256353102780483306684343446148676810842368831056830129265267424100281849644752911471303647562843934375062360570331370521498377845471259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanH0) + (((-q11EdgeS005G016082TAtanDown) * q11EdgeS005G016082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G016082TAtanUp - q11EdgeS005G016082TAtanDown)) = N3.frac (-1259327338088739742793256353102780483306684343446148676810842368831056830129265267424100281849644752911471303647562843934375062360570331370521498377845471259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt55 : (-1259327338105906706256896503675841040604489472640004226010903186644560455472567427199243053355297301504027297087270581824010434185236732556169315914347186149 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1259327338105906706256896503675841040604489472640004226010903186644560455472567427199243053355297301504027297087270581824010434185236732556169315914347186149 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanH0) - (((-q11EdgeS005G016082TAtanDown) * q11EdgeS005G016082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G016082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt59 : (-1259327338088739742793256353102780483306684343446148676810842368831056830129265267424100281849644752911471303647562843934375062360570331370521498377845471259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1259327338088739742793256353102780483306684343446148676810842368831056830129265267424100281849644752911471303647562843934375062360570331370521498377845471259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G016082TAtanDown * q11EdgeS005G016082TAtanH0) + (((-q11EdgeS005G016082TAtanDown) * q11EdgeS005G016082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G016082TAtanUp - q11EdgeS005G016082TAtanDown)) = q11EdgeS005G016082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_25dbee71dfb42e88 : q11EdgeS005G016082TAtanShifted.lo = N3.frac (1038155107411681366995081200305840603388328327723070615597929929630862200852684434310828214025514820242813065055289905945319698129696912145187399723929031055449597888368427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_fe08ceb048485771 : q11EdgeS005G016082TAtanShifted.hi = N3.frac (1038155107413318536211476934635488031542916300156183355855950849798489238528915183614041022243861488958682945427073805542751803025531045478457465224722842763313516144292053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G016082TAtanShifted_exact : atanS q11EdgeS005G016082TAtanReduced = q11EdgeS005G016082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G016082TAtanReduced q11EdgeS005G016082TAtanRatio q11EdgeS005G016082TAtanIndex q11EdgeS005G016082TAtanSeries q11EdgeS005G016082TAtanShifted
    q11EdgeS005G016082TAtanIndex_exact q11EdgeS005G016082TAtanRatio_exact q11EdgeS005G016082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G016082TAtanShifted.lo = N3.frac (1038155107411681366995081200305840603388328327723070615597929929630862200852684434310828214025514820242813065055289905945319698129696912145187399723929031055449597888368427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25dbee71dfb42e88
      have hBridge3 : q11EdgeS005G016082TAtanShifted.hi = N3.frac (1038155107413318536211476934635488031542916300156183355855950849798489238528915183614041022243861488958682945427073805542751803025531045478457465224722842763313516144292053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe08ceb048485771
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
      have hBridge22 : q11EdgeS005G016082TAtanSeries.lo = N3.frac (-1259327338105906706256896503675841040604489472640004226010903186644560455472567427199243053355297301504027297087270581824010434185236732556169315914347186149) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a50eac85f8972eb
      have hBridge23 : q11EdgeS005G016082TAtanSeries.hi = N3.frac (-1259327338088739742793256353102780483306684343446148676810842368831056830129265267424100281849644752911471303647562843934375062360570331370521498377845471259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e3d3f8322040f59
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1259327338105906706256896503675841040604489472640004226010903186644560455472567427199243053355297301504027297087270581824010434185236732556169315914347186149 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1038155107411681366995081200305840603388328327723070615597929929630862200852684434310828214025514820242813065055289905945319698129696912145187399723929031055449597888368427 : Int) * 500000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G016082TAtanSeries.lo) = N3.frac (1038155107411681366995081200305840603388328327723070615597929929630862200852684434310828214025514820242813065055289905945319698129696912145187399723929031055449597888368427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1259327338088739742793256353102780483306684343446148676810842368831056830129265267424100281849644752911471303647562843934375062360570331370521498377845471259 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1038155107413318536211476934635488031542916300156183355855950849798489238528915183614041022243861488958682945427073805542751803025531045478457465224722842763313516144292053 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G016082TAtanSeries.hi) = N3.frac (1038155107413318536211476934635488031542916300156183355855950849798489238528915183614041022243861488958682945427073805542751803025531045478457465224722842763313516144292053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (1038155107411681366995081200305840603388328327723070615597929929630862200852684434310828214025514820242813065055289905945319698129696912145187399723929031055449597888368427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1038155107411681366995081200305840603388328327723070615597929929630862200852684434310828214025514820242813065055289905945319698129696912145187399723929031055449597888368427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G016082TAtanSeries.lo) = q11EdgeS005G016082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (1038155107413318536211476934635488031542916300156183355855950849798489238528915183614041022243861488958682945427073805542751803025531045478457465224722842763313516144292053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1038155107413318536211476934635488031542916300156183355855950849798489238528915183614041022243861488958682945427073805542751803025531045478457465224722842763313516144292053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G016082TAtanSeries.hi) = q11EdgeS005G016082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G016082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_cc696ebce8d19b46 : q11EdgeS005G016082TAtanPositive.lo = N3.frac (1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e71e8fbbbff65571 : q11EdgeS005G016082TAtanPositive.hi = N3.frac (1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082TAtanPositive_exact : atanP q11EdgeS005G016082TAtanMagnitude = q11EdgeS005G016082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082TAtanMagnitude q11EdgeS005G016082TAtanReduced q11EdgeS005G016082TAtanShifted q11EdgeS005G016082TAtanPositive q11EdgeS005G016082TAtanReduced_exact q11EdgeS005G016082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G016082TAtanMagnitude = N3.frac (153711039) (100000000) := by simp only [q11EdgeS005G016082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082TAtanShifted.lo = N3.frac (1038155107411681366995081200305840603388328327723070615597929929630862200852684434310828214025514820242813065055289905945319698129696912145187399723929031055449597888368427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25dbee71dfb42e88
  have hBridge3 : q11EdgeS005G016082TAtanShifted.hi = N3.frac (1038155107413318536211476934635488031542916300156183355855950849798489238528915183614041022243861488958682945427073805542751803025531045478457465224722842763313516144292053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe08ceb048485771
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (100000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 100000000 < (153711039 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G016082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1038155107413318536211476934635488031542916300156183355855950849798489238528915183614041022243861488958682945427073805542751803025531045478457465224722842763313516144292053 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082TAtanShifted.hi) = N3.frac (1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1038155107411681366995081200305840603388328327723070615597929929630862200852684434310828214025514820242813065055289905945319698129696912145187399723929031055449597888368427 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082TAtanShifted.lo) = N3.frac (1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G016082TAtanPositive.lo = N3.frac (1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc696ebce8d19b46
  have hBridge46 : q11EdgeS005G016082TAtanPositive.hi = N3.frac (1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e71e8fbbbff65571
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082TAtanShifted.hi) = q11EdgeS005G016082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082TAtanShifted.lo) = q11EdgeS005G016082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G016082TAtanValue_exact : atanI q11LiteralS005G016082T = q11EdgeS005G016082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G016082T q11EdgeS005G016082TAtanMagnitude q11EdgeS005G016082TAtanPositive q11EdgeS005G016082TAtanValue q11EdgeS005G016082TAtanMagnitude_exact q11EdgeS005G016082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G016082T = N3.frac (153711039) (100000000) := by simp only [q11LiteralS005G016082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082TAtanPositive.lo = N3.frac (1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc696ebce8d19b46
  have hBridge3 : q11EdgeS005G016082TAtanPositive.hi = N3.frac (1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e71e8fbbbff65571
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (100000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 100000000 ≤ (153711039 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G016082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (1092936054110 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1650760909031484447304123199217106221448203691978029264207507034710682814655550053219614510448359352114518226144264734790058500207373143242943933429145897478395831204708352 rfl
  have hInt11 : (1789160929996410092935613962320737366031477353888241272792460078750414222675272029839157945981222416252093034308992246020996880502268282574167506940635426785451732846448427 : Int) * 1099511627776 < ((1092936054110 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 149164383115509089496952605148118434455100030727169142070262248442275521026195128966871101231576594648930146493991410212507311817888179145815631088230102521604168795291647 rfl
  have hBridge12 : (rdn q11EdgeS005G016082TAtanPositive.lo) = N3.frac (1092936054110) 1099511627776 := root129_rdn_cert (1092936054110 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((1092936054112 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1650922216843717090295201368838425985895987731994153850737254875536631518141906787996302385793073585176624414514007348540195718757131355028440459030069946286329696782123007 rfl
  have hInt15 : (1789160929998047262161009323111119761870070705343180136329997517531567252382891625558135545877977810878895342739175825352246227261293696632450401501555545105259448924958933 : Int) * 1099511627776 ≤ (1092936054112 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 149003075303276446505874435526798670007315990711044555540514407616326817539838394190183225886862361586823958124248796462370093268129967360319105487306053713670303217876992 rfl
  have hBridge16 : (rup q11EdgeS005G016082TAtanPositive.hi) = N3.frac (1092936054112) 1099511627776 := root129_rup_cert (1092936054112 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G016082TAtanValue.lo = N3.frac (546468027055) (549755813888) := by simp only [q11EdgeS005G016082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G016082TAtanValue.hi = N3.frac (34154251691) (34359738368) := by simp only [q11EdgeS005G016082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1092936054110 : Int) * 549755813888 = (546468027055 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G016082TAtanPositive.lo) = q11EdgeS005G016082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1092936054112 : Int) * 34359738368 = (34154251691 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G016082TAtanPositive.hi) = q11EdgeS005G016082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G016082T : QI := ⟨((546468027055 : Rat) / 274877906944), ((34154251691 : Rat) / 17179869184)⟩
theorem q11EdgeS005G016082T_exact : smul 2 (atanI q11LiteralS005G016082T) = q11EdgeS005G016082T := by
  exact q11TFromAtan082_exact q11LiteralS005G016082T q11EdgeS005G016082TAtanValue q11EdgeS005G016082T q11EdgeS005G016082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G016082TAtanValue.lo = N3.frac (546468027055) (549755813888) := by simp only [q11EdgeS005G016082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G016082TAtanValue.hi = N3.frac (34154251691) (34359738368) := by simp only [q11EdgeS005G016082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G016082T.lo = N3.frac (546468027055) (274877906944) := by simp only [q11EdgeS005G016082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G016082T.hi = N3.frac (34154251691) (17179869184) := by simp only [q11EdgeS005G016082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (546468027055 : Int) * (274877906944 : Int) = (546468027055 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G016082TAtanValue.lo) = N3.frac (546468027055) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (546468027055 : Int) * 274877906944 = (546468027055 : Int) * 274877906944 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G016082TAtanValue.lo) = q11EdgeS005G016082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (34154251691 : Int) * (17179869184 : Int) = (34154251691 : Int) * 1 * 34359738368 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G016082TAtanValue.hi) = N3.frac (34154251691) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (34154251691 : Int) * 17179869184 = (34154251691 : Int) * 17179869184 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G016082TAtanValue.hi) = q11EdgeS005G016082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
