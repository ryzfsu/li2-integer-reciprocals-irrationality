/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G012.Edges08_08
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

def q11EdgeS005G012082PE : List EV := [q11EdgeS005G012082P00, q11EdgeS005G012082P01, q11EdgeS005G012082P02, q11EdgeS005G012082P03, q11EdgeS005G012082P04, q11EdgeS005G012082P05, q11EdgeS005G012082P06, q11EdgeS005G012082P07, q11EdgeS005G012082P08]
def q11EdgeS005G012082FE : List EV := [q11EdgeS005G012082F00, q11EdgeS005G012082F01, q11EdgeS005G012082F02, q11EdgeS005G012082F03, q11EdgeS005G012082F04]
theorem q11EdgeS005G012082PE_exact : q11PEdges q11EdgeS005G012082X q11EdgeS005G012082Y = q11EdgeS005G012082PE := by
  change [edge (q11EdgeS005G012082X - pinnedEdge 0) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X - pinnedEdge 1) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X - pinnedEdge 2) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X - pinnedEdge 3) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X - pinnedEdge 4) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X - pinnedEdge 5) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X - pinnedEdge 6) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X - pinnedEdge 7) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X - pinnedEdge 8) q11EdgeS005G012082Y] = q11EdgeS005G012082PE
  rw [q11EdgeS005G012082P00_exact, q11EdgeS005G012082P01_exact, q11EdgeS005G012082P02_exact, q11EdgeS005G012082P03_exact, q11EdgeS005G012082P04_exact, q11EdgeS005G012082P05_exact, q11EdgeS005G012082P06_exact, q11EdgeS005G012082P07_exact, q11EdgeS005G012082P08_exact]
  rfl
theorem q11EdgeS005G012082FE_exact : q11FEdges q11EdgeS005G012082X q11EdgeS005G012082Y = q11EdgeS005G012082FE := by
  change [edge (q11EdgeS005G012082X + frequencyEdge 0) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X + frequencyEdge 1) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X + frequencyEdge 2) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X + frequencyEdge 3) q11EdgeS005G012082Y, edge (q11EdgeS005G012082X + frequencyEdge 4) q11EdgeS005G012082Y] = q11EdgeS005G012082FE
  rw [q11EdgeS005G012082F00_exact, q11EdgeS005G012082F01_exact, q11EdgeS005G012082F02_exact, q11EdgeS005G012082F03_exact, q11EdgeS005G012082F04_exact]
  rfl
def q11EdgeS005G012082W : QI := ⟨((-108447626874880462331252544841779913026552665247761 : Rat) / 26855619544689190098698240000000000000000000000000), ((-433790507305629832692189881896354251268967287023011 : Rat) / 107422478178756760394792960000000000000000000000000)⟩
def q11EdgeS005G012082D : QI := ⟨((674638302761621581758777415629717639712468757 : Rat) / 220001235310093845288535982080000000000000000), ((674638303826200319339827472293294247517686053 : Rat) / 220001235310093845288535982080000000000000000)⟩
theorem q11EdgeS005G012082WCore_exact : q11WIcore q11EdgeS005G012082X q11EdgeS005G012082PE q11EdgeS005G012082FE q11EdgeS005G012082E0 q11EdgeS005G012082E2 q11LiteralS005G012082FS48 = q11EdgeS005G012082W := by
  exact q11WICore082_exact q11EdgeS005G012082X q11EdgeS005G012082PE q11EdgeS005G012082FE q11EdgeS005G012082E0 q11EdgeS005G012082E2 q11LiteralS005G012082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G012082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G012082X = (Li2Lean.P0.Q11Data.N3.frac (678723453294863809561) (800359831592118445000)) := by unfold q11EdgeS005G012082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G012082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25469500171) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (6367375043) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G012082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (36199378633) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (72398757295) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G012082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24208773215) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (24208773355) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G012082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28781231867) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (112426687) (4294967296))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G012082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1510052199) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (3020104399) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G012082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1644795991) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-1644795989) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G012082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9514211401) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-9514211399) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G012082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1150280543) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (-36808977367) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G012082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-58161911841) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-29080955861) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G012082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (427377761031) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (427377761047) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G012082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (317343824133) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1269375296537) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G012082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2495242291029) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2495242291049) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G012082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (251185797597) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (2009486380783) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G012082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5781406928049) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5781406928057) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G012082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (180585161153) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (180585161157) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G012082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-158007480711) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-316014961413) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G012082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-204003934641) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-204003934561) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G012082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((25469500171 : Int) * (549755813888) - (-29080955861) * (274877906944)) * (549755813888) = (80019956203) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (25469500171) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-29080955861) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (80019956203) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((6367375043 : Int) * (1099511627776) - (-58161911841) * (68719476736)) * (1099511627776) = (160039912529) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (6367375043) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-58161911841) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (160039912529) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (80019956203) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (160039912529) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((180585161153 : Int) * (1099511627776) - (-316014961413) * (1099511627776)) * (549755813888) = (248300061283) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (180585161153) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-316014961413) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (248300061283) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((180585161157 : Int) * (549755813888) - (-158007480711) * (1099511627776)) * (1099511627776) = (496600122579) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (180585161157) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-158007480711) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (496600122579) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082E0.g q11EdgeS005G012082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (248300061283) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (496600122579) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((80019956203 : Int) * (549755813888) + (248300061283) * (549755813888)) * (274877906944) = (164160008743) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (80019956203) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (248300061283) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (164160008743) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((160039912529 : Int) * (1099511627776) + (496600122579) * (1099511627776)) * (274877906944) = (164160008777) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (160039912529) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (496600122579) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (164160008777) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082E0.g q11EdgeS005G012082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (164160008743) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (164160008777) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (419619055385768595292160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((678723453294863809561 : Int) * (1257187716482548928405104471)) * (419619055385768595292160000000000000000000000000) = (853282788370919782343901057387965711197253647231) * (800359831592118445000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (678723453294863809561) (800359831592118445000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (853282788370919782343901057387965711197253647231) (419619055385768595292160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (52452381923221074411520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((678723453294863809561 : Int) * (157148464642155793327314923)) * (52452381923221074411520000000000000000000000000) = (106660348601909784362117711613147380994945378803) * (800359831592118445000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (678723453294863809561) (800359831592118445000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (106660348601909784362117711613147380994945378803) (52452381923221074411520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (800359831592118445000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (800359831592118445000) ≤ (678723453294863809561) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (678723453294863809561) (800359831592118445000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G012082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (853282788370919782343901057387965711197253647231) (419619055385768595292160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (106660348601909784362117711613147380994945378803) (52452381923221074411520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((427377761031 : Int) * (1099511627776) - (180585161157) * (1099511627776)) * (549755813888) = (123396299937) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (427377761031) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (180585161157) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (123396299937) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((427377761047 : Int) * (1099511627776) - (180585161153) * (1099511627776)) * (549755813888) = (123396299947) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (427377761047) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (180585161153) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (123396299947) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F00.g q11EdgeS005G012082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (123396299937) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (123396299947) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (419619055385768595292160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (419619055385768595292160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((853282788370919782343901057387965711197253647231 : Int) * (549755813888) + (123396299937) * (419619055385768595292160000000000000000000000000)) * (419619055385768595292160000000000000000000000000) = (947469038901799619269836838833468946060534897231) * (419619055385768595292160000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (853282788370919782343901057387965711197253647231) (419619055385768595292160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (123396299937) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (947469038901799619269836838833468946060534897231) (419619055385768595292160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (52452381923221074411520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (52452381923221074411520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((106660348601909784362117711613147380994945378803 : Int) * (549755813888) + (123396299947) * (52452381923221074411520000000000000000000000000)) * (52452381923221074411520000000000000000000000000) = (118433629919223867246950477957098606275707097553) * (52452381923221074411520000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (106660348601909784362117711613147380994945378803) (52452381923221074411520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (123396299947) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (118433629919223867246950477957098606275707097553) (52452381923221074411520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G012082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F00.g q11EdgeS005G012082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (947469038901799619269836838833468946060534897231) (419619055385768595292160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (118433629919223867246950477957098606275707097553) (52452381923221074411520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (419619055385768595292160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (419619055385768595292160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((947469038901799619269836838833468946060534897231 : Int) * (2000000000000000000000) + (1693147180559945309417) * (419619055385768595292160000000000000000000000000)) * (419619055385768595292160000000000000000000000000) = (1302707449169620434798204557082483936417670257231) * (419619055385768595292160000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (947469038901799619269836838833468946060534897231) (419619055385768595292160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1302707449169620434798204557082483936417670257231) (419619055385768595292160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (52452381923221074411520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (52452381923221074411520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((118433629919223867246950477957098606275707097553 : Int) * (1000000000000000000000) + (846573590279972654709) * (52452381923221074411520000000000000000000000000)) * (52452381923221074411520000000000000000000000000) = (162838431202701469188022668929187090607554777553) * (52452381923221074411520000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (118433629919223867246950477957098606275707097553) (52452381923221074411520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (162838431202701469188022668929187090607554777553) (52452381923221074411520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G012082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F00.g q11EdgeS005G012082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1302707449169620434798204557082483936417670257231) (419619055385768595292160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (162838431202701469188022668929187090607554777553) (52452381923221074411520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0169 : ((25469500171 : Int) * (1099511627776) - (72398757295) * (274877906944)) * (1099511627776) = (29479243389) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (25469500171) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (72398757295) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (29479243389) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((6367375043 : Int) * (549755813888) - (36199378633) * (68719476736)) * (549755813888) = (14739621711) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (6367375043) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (36199378633) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (14739621711) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (29479243389) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (14739621711) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (29479243389)) * (34359738368000000000000) = (68784901241) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (29479243389) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (68784901241) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (14739621711)) * (17179869184000000000000) = (34392450659) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (14739621711) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (34392450659) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (68784901241) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (34392450659) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((36199378633 : Int) * (549755813888) - (24208773355) * (549755813888)) * (274877906944) = (5995302639) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (36199378633) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (24208773355) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5995302639) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((72398757295 : Int) * (549755813888) - (24208773215) * (1099511627776)) * (1099511627776) = (23981210865) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (72398757295) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (24208773215) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (23981210865) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5995302639) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (23981210865) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (5995302639)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (5995302639) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (23981210865)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (23981210865) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((24208773215 : Int) * (4294967296) - (112426687) * (549755813888)) * (549755813888) = (9818157279) * (549755813888) * (4294967296) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (24208773215) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (112426687) (4294967296)) = (Li2Lean.P0.Q11Data.N3.frac (9818157279) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((24208773355 : Int) * (1099511627776) - (28781231867) * (549755813888)) * (1099511627776) = (19636314843) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (24208773355) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (28781231867) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (19636314843) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9818157279) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (19636314843) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (9818157279)) * (2748779069440000000000) = (14099221588865788529) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (9818157279) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (14099221588865788529) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (19636314843)) * (5497558138880000000000) = (28198443587001671093) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (19636314843) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (28198443587001671093) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14099221588865788529) (2748779069440000000000)), (Li2Lean.P0.Q11Data.N3.frac (28198443587001671093) (5497558138880000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((28781231867 : Int) * (274877906944) - (3020104399) * (1099511627776)) * (1099511627776) = (16700814271) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (28781231867) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3020104399) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (16700814271) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((112426687 : Int) * (137438953472) - (1510052199) * (4294967296)) * (137438953472) = (2087601785) * (4294967296) * (137438953472) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (112426687) (4294967296)) - (Li2Lean.P0.Q11Data.N3.frac (1510052199) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (2087601785) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16700814271) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2087601785) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (16700814271)) * (412316860416000000000000) = (3456052051170312063359) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (16700814271) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3456052051170312063359) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (2087601785)) * (10307921510400000000000) = (86401301325819106853) * (375000000000) * (137438953472) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (2087601785) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (86401301325819106853) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3456052051170312063359) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (86401301325819106853) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((1510052199 : Int) * (549755813888) - (-1644795989) * (137438953472)) * (549755813888) = (7685004785) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (1510052199) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-1644795989) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (7685004785) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((3020104399 : Int) * (549755813888) - (-1644795991) * (274877906944)) * (549755813888) = (7685004789) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (3020104399) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-1644795991) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (7685004789) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7685004785) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (7685004789) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (7685004785)) * (824633720832000000000) = (8018662850218232009) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (7685004785) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (8018662850218232009) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (7685004789)) * (1374389534720000000000) = (13364438090653165131) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (7685004789) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (13364438090653165131) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8018662850218232009) (824633720832000000000)), (Li2Lean.P0.Q11Data.N3.frac (13364438090653165131) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0428 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((-1644795991 : Int) * (549755813888) - (-9514211399) * (549755813888)) * (34359738368) = (491838463) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (-1644795991) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-9514211399) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (491838463) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((-1644795989 : Int) * (549755813888) - (-9514211401) * (549755813888)) * (137438953472) = (1967353853) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (-1644795989) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-9514211401) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1967353853) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (491838463) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (1967353853) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (491838463)) * (3221225472000000000000) = (39551043203610786853) * (93750000000) * (34359738368) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (491838463) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (39551043203610786853) (3221225472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (1967353853)) * (12884901888000000000000) = (158204172894857848943) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1967353853) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (158204172894857848943) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (39551043203610786853) (3221225472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (158204172894857848943) (12884901888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((-9514211401 : Int) * (1099511627776) - (-36808977367) * (549755813888)) * (1099511627776) = (17780554565) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-9514211401) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-36808977367) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17780554565) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-9514211399 : Int) * (34359738368) - (-1150280543) * (549755813888)) * (549755813888) = (8890277289) * (549755813888) * (34359738368) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-9514211399) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-1150280543) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (8890277289) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17780554565) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (8890277289) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (17780554565)) * (20615843020800000000000) = (333385398090193889087) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (17780554565) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (333385398090193889087) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (8890277289)) * (17179869184000000000000) = (277821165278286574237) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (8890277289) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (277821165278286574237) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (333385398090193889087) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (277821165278286574237) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-1150280543 : Int) * (549755813888) - (-29080955861) * (34359738368)) * (549755813888) = (10676467173) * (34359738368) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-1150280543) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (-29080955861) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10676467173) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-36808977367 : Int) * (1099511627776) - (-58161911841) * (1099511627776)) * (549755813888) = (10676467237) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-36808977367) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-58161911841) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10676467237) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P07.g q11EdgeS005G012082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10676467173) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (10676467237) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (10676467173)) * (17179869184000000000000) = (333639599152691177609) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10676467173) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (333639599152691177609) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (10676467237)) * (51539607552000000000000) = (1000918803458073532763) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10676467237) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1000918803458073532763) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P07.g q11EdgeS005G012082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (333639599152691177609) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1000918803458073532763) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((317343824133 : Int) * (1099511627776) - (427377761047) * (274877906944)) * (1099511627776) = (841997535485) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (317343824133) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (427377761047) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (841997535485) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((1269375296537 : Int) * (1099511627776) - (427377761031) * (1099511627776)) * (549755813888) = (420998767753) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (1269375296537) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (427377761031) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (420998767753) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (841997535485) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (420998767753) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (841997535485)) * (41231686041600000000000) = (24571027390151176693727) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (841997535485) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (24571027390151176693727) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (420998767753)) * (103079215104000000000000) = (61427568476909987712623) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (420998767753) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (61427568476909987712623) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24571027390151176693727) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (61427568476909987712623) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0620 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((2495242291029 : Int) * (1099511627776) - (1269375296537) * (1099511627776)) * (274877906944) = (306466748623) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (2495242291029) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1269375296537) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (306466748623) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((2495242291049 : Int) * (274877906944) - (317343824133) * (1099511627776)) * (1099511627776) = (1225866994517) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (2495242291049) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (317343824133) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1225866994517) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F02.g q11EdgeS005G012082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (306466748623) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1225866994517) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (306466748623)) * (82463372083200000000000) = (19984043162188198090963) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (306466748623) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (19984043162188198090963) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (1225866994517)) * (329853488332800000000000) = (79936172650382989053377) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1225866994517) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (79936172650382989053377) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F02.g q11EdgeS005G012082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19984043162188198090963) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (79936172650382989053377) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((251185797597 : Int) * (1099511627776) - (2495242291049) * (68719476736)) * (1099511627776) = (1523730470503) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (251185797597) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (2495242291049) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1523730470503) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((2009486380783 : Int) * (1099511627776) - (2495242291029) * (549755813888)) * (1099511627776) = (1523730470537) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (2009486380783) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2495242291029) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1523730470537) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F03.g q11EdgeS005G012082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1523730470503) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1523730470537) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1523730470503)) * (549755813888000000000000) = (3396667340252183660267) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1523730470503) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3396667340252183660267) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1523730470537)) * (549755813888000000000000) = (3396667340327975732293) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1523730470537) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3396667340327975732293) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F03.g q11EdgeS005G012082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3396667340252183660267) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3396667340327975732293) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((5781406928049 : Int) * (549755813888) - (2009486380783) * (1099511627776)) * (1099511627776) = (1762434166483) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (5781406928049) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2009486380783) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1762434166483) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((5781406928057 : Int) * (68719476736) - (251185797597) * (1099511627776)) * (1099511627776) = (1762434166505) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (5781406928057) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (251185797597) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (1762434166505) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F04.g q11EdgeS005G012082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1762434166483) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1762434166505) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1762434166483)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1762434166483) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1762434166505)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1762434166505) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F04.g q11EdgeS005G012082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (52452381923221074411520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (52452381923221074411520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((164160008743 : Int) * (52452381923221074411520000000000000000000000000) - (162838431202701469188022668929187090607554777553) * (274877906944)) * (52452381923221074411520000000000000000000000000) = (-131513311003567555303599516807881624909312590053) * (274877906944) * (52452381923221074411520000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (164160008743) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (162838431202701469188022668929187090607554777553) (52452381923221074411520000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-131513311003567555303599516807881624909312590053) (52452381923221074411520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (419619055385768595292160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (419619055385768595292160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((164160008777 : Int) * (419619055385768595292160000000000000000000000000) - (1302707449169620434798204557082483936417670257231) * (274877906944)) * (419619055385768595292160000000000000000000000000) = (-1052106487524645905884280164830515552628607757231) * (274877906944) * (419619055385768595292160000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (164160008777) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1302707449169620434798204557082483936417670257231) (419619055385768595292160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1052106487524645905884280164830515552628607757231) (419619055385768595292160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082E0.g q11EdgeS005G012082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G012082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F00.g q11EdgeS005G012082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-131513311003567555303599516807881624909312590053) (52452381923221074411520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1052106487524645905884280164830515552628607757231) (419619055385768595292160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (34359738368000000000000) + (68784901241) * (1)) * (34359738368000000000000) = (68784901241) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (68784901241) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (68784901241) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (17179869184000000000000) + (34392450659) * (1)) * (17179869184000000000000) = (34392450659) * (1) * (17179869184000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (34392450659) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (34392450659) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (68784901241) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (34392450659) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((68784901241 : Int) * (1) + (0) * (34359738368000000000000)) * (34359738368000000000000) = (68784901241) * (34359738368000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (68784901241) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (68784901241) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((34392450659 : Int) * (1) + (0) * (17179869184000000000000)) * (17179869184000000000000) = (34392450659) * (17179869184000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (34392450659) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (34392450659) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (68784901241) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (34392450659) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((68784901241 : Int) * (2748779069440000000000) + (14099221588865788529) * (34359738368000000000000)) * (68719476736000000000000) = (352480539859214515707) * (34359738368000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (68784901241) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14099221588865788529) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (352480539859214515707) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((34392450659 : Int) * (5497558138880000000000) + (28198443587001671093) * (17179869184000000000000)) * (137438953472000000000000) = (704961089950181382597) * (17179869184000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (34392450659) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (28198443587001671093) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (704961089950181382597) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (352480539859214515707) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (704961089950181382597) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((352480539859214515707 : Int) * (412316860416000000000000) + (3456052051170312063359) * (68719476736000000000000)) * (412316860416000000000000) = (5570935290325599157601) * (68719476736000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (352480539859214515707) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3456052051170312063359) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5570935290325599157601) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((704961089950181382597 : Int) * (10307921510400000000000) + (86401301325819106853) * (137438953472000000000000)) * (412316860416000000000000) = (5570935322883308421911) * (137438953472000000000000) * (10307921510400000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (704961089950181382597) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (86401301325819106853) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5570935322883308421911) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5570935290325599157601) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5570935322883308421911) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((5570935290325599157601 : Int) * (824633720832000000000) + (8018662850218232009) * (412316860416000000000000)) * (137438953472000000000000) = (3193422238478238387367) * (412316860416000000000000) * (824633720832000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (5570935290325599157601) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (8018662850218232009) (824633720832000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3193422238478238387367) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((5570935322883308421911 : Int) * (1374389534720000000000) + (13364438090653165131) * (412316860416000000000000)) * (412316860416000000000000) = (9580266750079257961211) * (412316860416000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (5570935322883308421911) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (13364438090653165131) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9580266750079257961211) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3193422238478238387367) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9580266750079257961211) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((3193422238478238387367 : Int) * (3221225472000000000000) + (39551043203610786853) * (137438953472000000000000)) * (82463372083200000000000) = (2928560049099379175857) * (137438953472000000000000) * (3221225472000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (3193422238478238387367) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (39551043203610786853) (3221225472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2928560049099379175857) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((9580266750079257961211 : Int) * (12884901888000000000000) + (158204172894857848943) * (412316860416000000000000)) * (137438953472000000000000) = (4880933427571569709129) * (412316860416000000000000) * (12884901888000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (9580266750079257961211) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (158204172894857848943) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4880933427571569709129) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2928560049099379175857) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (4880933427571569709129) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((2928560049099379175857 : Int) * (20615843020800000000000) + (333385398090193889087) * (82463372083200000000000)) * (5497558138880000000000) = (284140109430676982147) * (82463372083200000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (2928560049099379175857) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (333385398090193889087) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (284140109430676982147) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((4880933427571569709129 : Int) * (17179869184000000000000) + (277821165278286574237) * (137438953472000000000000)) * (5497558138880000000000) = (284140109991914492121) * (137438953472000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (4880933427571569709129) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (277821165278286574237) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (284140109991914492121) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (284140109430676982147) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (284140109991914492121) (5497558138880000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((284140109430676982147 : Int) * (17179869184000000000000) + (333639599152691177609) * (5497558138880000000000)) * (137438953472000000000000) = (9772619528988453974547) * (5497558138880000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (284140109430676982147) (5497558138880000000000)) + (Li2Lean.P0.Q11Data.N3.frac (333639599152691177609) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9772619528988453974547) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((284140109991914492121 : Int) * (51539607552000000000000) + (1000918803458073532763) * (5497558138880000000000)) * (412316860416000000000000) = (29317858677058175171179) * (5497558138880000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (284140109991914492121) (5497558138880000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1000918803458073532763) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (29317858677058175171179) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P07.g q11EdgeS005G012082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9772619528988453974547) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (29317858677058175171179) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (9772619528988453974547)) * (68719476736000000000000) = (9772619528988453974547) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9772619528988453974547) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9772619528988453974547) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (29317858677058175171179)) * (206158430208000000000000) = (29317858677058175171179) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (29317858677058175171179) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (29317858677058175171179) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P07.g q11EdgeS005G012082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9772619528988453974547) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (29317858677058175171179) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (52452381923221074411520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (40283429317033785148047360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-131513311003567555303599516807881624909312590053 : Int) * (206158430208000000000000) - (29317858677058175171179) * (52452381923221074411520000000000000000000000000)) * (40283429317033785148047360000000000000000000000000) = (-106730942683115812538536173138835196889496356270079) * (52452381923221074411520000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-131513311003567555303599516807881624909312590053) (52452381923221074411520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (29317858677058175171179) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-106730942683115812538536173138835196889496356270079) (40283429317033785148047360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (419619055385768595292160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (13427809772344595049349120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-1052106487524645905884280164830515552628607757231 : Int) * (68719476736000000000000) - (9772619528988453974547) * (419619055385768595292160000000000000000000000000)) * (13427809772344595049349120000000000000000000000000) = (-35576980872379256611124355658345989681042938465767) * (419619055385768595292160000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-1052106487524645905884280164830515552628607757231) (419619055385768595292160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9772619528988453974547) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-35576980872379256611124355658345989681042938465767) (13427809772344595049349120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082E0.g q11EdgeS005G012082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G012082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F00.g q11EdgeS005G012082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P07.g q11EdgeS005G012082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-106730942683115812538536173138835196889496356270079) (40283429317033785148047360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-35576980872379256611124355658345989681042938465767) (13427809772344595049349120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (41231686041600000000000) + (24571027390151176693727) * (1)) * (41231686041600000000000) = (24571027390151176693727) * (1) * (41231686041600000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (24571027390151176693727) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24571027390151176693727) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (103079215104000000000000) + (61427568476909987712623) * (1)) * (103079215104000000000000) = (61427568476909987712623) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (61427568476909987712623) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (61427568476909987712623) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24571027390151176693727) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (61427568476909987712623) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((24571027390151176693727 : Int) * (82463372083200000000000) + (19984043162188198090963) * (41231686041600000000000)) * (82463372083200000000000) = (69126097942490551478417) * (41231686041600000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (24571027390151176693727) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (19984043162188198090963) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (69126097942490551478417) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((61427568476909987712623 : Int) * (329853488332800000000000) + (79936172650382989053377) * (103079215104000000000000)) * (549755813888000000000000) = (460840652960824916222951) * (103079215104000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (61427568476909987712623) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (79936172650382989053377) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (460840652960824916222951) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F02.g q11EdgeS005G012082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (69126097942490551478417) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (460840652960824916222951) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((69126097942490551478417 : Int) * (549755813888000000000000) + (3396667340252183660267) * (82463372083200000000000)) * (1649267441664000000000000) = (1392711960870567580549141) * (82463372083200000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (69126097942490551478417) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3396667340252183660267) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1392711960870567580549141) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((460840652960824916222951 : Int) * (549755813888000000000000) + (3396667340327975732293) * (549755813888000000000000)) * (137438953472000000000000) = (116059330075288222988811) * (549755813888000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (460840652960824916222951) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3396667340327975732293) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (116059330075288222988811) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F02.g q11EdgeS005G012082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F03.g q11EdgeS005G012082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1392711960870567580549141) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (116059330075288222988811) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((1392711960870567580549141 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1392711960870567580549141) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (1392711960870567580549141) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1392711960870567580549141) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((116059330075288222988811 : Int) * (1) + (0) * (137438953472000000000000)) * (137438953472000000000000) = (116059330075288222988811) * (137438953472000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (116059330075288222988811) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (116059330075288222988811) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F02.g q11EdgeS005G012082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F03.g q11EdgeS005G012082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F04.g q11EdgeS005G012082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1392711960870567580549141) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (116059330075288222988811) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (40283429317033785148047360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (80566858634067570296094720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-106730942683115812538536173138835196889496356270079 : Int) * (137438953472000000000000) - (116059330075288222988811) * (40283429317033785148047360000000000000000000000000)) * (80566858634067570296094720000000000000000000000000) = (-281495986347983409363842230828858642108261511368283) * (40283429317033785148047360000000000000000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-106730942683115812538536173138835196889496356270079) (40283429317033785148047360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (116059330075288222988811) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-281495986347983409363842230828858642108261511368283) (80566858634067570296094720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (13427809772344595049349120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (322267434536270281184378880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-35576980872379256611124355658345989681042938465767 : Int) * (1649267441664000000000000) - (1392711960870567580549141) * (13427809772344595049349120000000000000000000000000)) * (322267434536270281184378880000000000000000000000000) = (-1125983944857682364293442226234224800930417486069033) * (13427809772344595049349120000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-35576980872379256611124355658345989681042938465767) (13427809772344595049349120000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1392711960870567580549141) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1125983944857682364293442226234224800930417486069033) (322267434536270281184378880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082E0.g q11EdgeS005G012082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G012082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F00.g q11EdgeS005G012082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P07.g q11EdgeS005G012082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F02.g q11EdgeS005G012082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F03.g q11EdgeS005G012082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F04.g q11EdgeS005G012082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-281495986347983409363842230828858642108261511368283) (80566858634067570296094720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1125983944857682364293442226234224800930417486069033) (322267434536270281184378880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-204003934561) * (51539607552000000000000)) * (51539607552000000000000) = (14024698002972333314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-204003934561) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14024698002972333314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-204003934641) * (103079215104000000000000)) * (103079215104000000000000) = (28049396013529219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-204003934641) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (28049396013529219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G012082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14024698002972333314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (28049396013529219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (14024698002972333314171)) * (25769803776000000000000) = (14024698002972333314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (14024698002972333314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14024698002972333314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (28049396013529219454039)) * (51539607552000000000000) = (28049396013529219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (28049396013529219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (28049396013529219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G012082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14024698002972333314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (28049396013529219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (80566858634067570296094720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (26855619544689190098698240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-281495986347983409363842230828858642108261511368283 : Int) * (51539607552000000000000) - (28049396013529219454039) * (80566858634067570296094720000000000000000000000000)) * (26855619544689190098698240000000000000000000000000) = (-108447626874880462331252544841779913026552665247761) * (80566858634067570296094720000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-281495986347983409363842230828858642108261511368283) (80566858634067570296094720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (28049396013529219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-108447626874880462331252544841779913026552665247761) (26855619544689190098698240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (322267434536270281184378880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (107422478178756760394792960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-1125983944857682364293442226234224800930417486069033 : Int) * (25769803776000000000000) - (14024698002972333314171) * (322267434536270281184378880000000000000000000000000)) * (107422478178756760394792960000000000000000000000000) = (-433790507305629832692189881896354251268967287023011) * (322267434536270281184378880000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-1125983944857682364293442226234224800930417486069033) (322267434536270281184378880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (14024698002972333314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-433790507305629832692189881896354251268967287023011) (107422478178756760394792960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082E0.g q11EdgeS005G012082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G012082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F00.g q11EdgeS005G012082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P07.g q11EdgeS005G012082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F02.g q11EdgeS005G012082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F03.g q11EdgeS005G012082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F04.g q11EdgeS005G012082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G012082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-108447626874880462331252544841779913026552665247761) (26855619544689190098698240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-433790507305629832692189881896354251268967287023011) (107422478178756760394792960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G012082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-108447626874880462331252544841779913026552665247761) (26855619544689190098698240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-433790507305629832692189881896354251268967287023011) (107422478178756760394792960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G012082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082E0.g q11EdgeS005G012082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G012082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F00.g q11EdgeS005G012082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P07.g q11EdgeS005G012082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F02.g q11EdgeS005G012082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F03.g q11EdgeS005G012082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F04.g q11EdgeS005G012082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G012082FS48.v))) q11EdgeS005G012082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082E0.g q11EdgeS005G012082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G012082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F00.g q11EdgeS005G012082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P00.g q11EdgeS005G012082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P01.g q11EdgeS005G012082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P02.g q11EdgeS005G012082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P03.g q11EdgeS005G012082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P04.g q11EdgeS005G012082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P05.g q11EdgeS005G012082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P06.g q11EdgeS005G012082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082P07.g q11EdgeS005G012082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F01.g q11EdgeS005G012082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F02.g q11EdgeS005G012082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F03.g q11EdgeS005G012082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G012082F04.g q11EdgeS005G012082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G012082FS48.v))) = q11EdgeS005G012082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G012082DCore_exact : q11DIcore q11EdgeS005G012082Xp q11EdgeS005G012082Yp q11EdgeS005G012082PE q11EdgeS005G012082FE q11EdgeS005G012082E0 q11EdgeS005G012082E2 q11LiteralS005G012082FS48 = q11EdgeS005G012082D := by
  refine q11DICore082_exact q11EdgeS005G012082Xp q11EdgeS005G012082Yp q11EdgeS005G012082PE q11EdgeS005G012082FE q11EdgeS005G012082E0 q11EdgeS005G012082E2 q11LiteralS005G012082FS48 q11EdgeGlobals082L11 q11EdgeS005G012082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G012082Xp = N3.frac (-199648164530550000) (160071966318423689) := by simp only [q11EdgeS005G012082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G012082Yp = N3.frac (-8031480286919024781) (32014393263684737800) := by simp only [q11EdgeS005G012082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G012082FS48.c0 = N3.frac (-2454556864108200753223703464342838990363308480593025198739687869743717681442512180945660476502829153876166843467682087596637221368082800793714243437323307593502021513006205314493898409504440214696867956272601147117158867153758920314384438024215144098267798881378113609214822298026468758723439949366821178056268460333887362901549946565539021720063714861783839706307670562243240145206515036304269538855983309280630041418215621191659900659058524055756948244808166649061424796318042488694256917642692414256693780421789329551377200931670240251666860861429439983624986919488316926226584013297759502793165833701649194502220427839771837181025492126572181682242859786894923388206362648700885426026581171658871684524076464605814926674665883373490554591074835947326307634812543041241649857150992740231420381956864709215214779350850440319) (6414066110121484728918181179541936433370346542155834127493233052970347711705752273432033812194234234782162313142845546259261190829145878370835177502535399790234590911482617658064470725081886579873610848738605786307652636041166345333531409318439874278372461605549334370393553892214772588664586472136146112664003244462708055056413878090866606139900590446775617023481667296638034800061269014289079667124798713011440076828633958518326418253038005665567090802248839402693833311788257173581675212846773260735048463035731295933665774878756867438216333087612568255920099225606449636174917748219151604874389179042763028189722829547156292367378846262050977959118250467158805586894833765630887185672565593856604289860222358461263832417939511197431279647583061788353197499269542053573140238607389058059533350222151257536785220649149559681) := by simp only [q11LiteralS005G012082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G012082FS48.c1 = N3.frac (1011596549652023315313301429008632647774011111771362295697415062163770833122828085584742726526511912049981129768678447462278176752439714749938008598198598331677836816215209691927381099086100265405527557144044307185550952846623489842405688531732526501951878498127261610112510990068504175397812801779695058130207432434154859486511556788415981967591600959975307093577664610011046052750316123542967517966832775425525873984705953143153631690529765078658236418863184717576727312035571180397403690845104473147845614789143553446514378627474063266106229904924640876796528672063396775709589086897271281767289977158537224059069915024694673673150869184489323725966993147117009585056428972243220696316860873343387009541971519631985728090107306213423819061653165003654138647137953202966920695624934876193903125514973814131862446796106229854171819647650316791) (1026712174343509151671673720092768974696734106421474696319391182233637289179891505891289341122770745077707552765311160571781947320616649649966063234776458660345967422703079196792863157770732463942464071919465568519009689489020395129375841956104397481078511701875370603110150286968978554689785939150494336034471852209005822666700732196767754461051580491353387481152228776998987545288364590318021780198614557366781423168705531300608002701580551245895759950849262274657512532868564242179526048986441816676619546013220819981447384235704578736773961434405818408844675608772276020206152759189257754903814093412874460006920446509678732700440832263161566721464859086558652945484720099920582364828763116877270453252255333106568534241350104347249928017427283238135190694656721543098112268826988814742182694938178079539551900529905369405953180352349683209) := by simp only [q11LiteralS005G012082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G012082FS48.s0 = N3.frac (-5925824387025679481652622125018192008952062832598378259084912448100644834124236725963092123138117061847842375499661722540004438450414251938263243091016816385387003422505473824848594798297878836457976124340628224758429809885147313288391562539646917562756356584001787541132508188670695174805684276688882035428953644567485815217530515160399954793930778544361700712664766870531738799896798481897459928928399625960904511946137372717196499721682849303135216145329978525384571465748146249042902068514321871715410737171695557260726701993661558090247724332251905143081085339517535561408606045063213516421255986099021809849023515373627299285675090064576054870288091412526491420998300906943230864118634018106486003598284070369674129788438646222953119336197948468797793816694421184200809307318301575792906346777307082283279715832000000000) (6414066110121484728918181179541936433370346542155834127493233052970347711705752273432033812194234234782162313142845546259261190829145878370835177502535399790234590911482617658064470725081886579873610848738605786307652636041166345333531409318439874278372461605549334370393553892214772588664586472136146112664003244462708055056413878090866606139900590446775617023481667296638034800061269014289079667124798713011440076828633958518326418253038005665567090802248839402693833311788257173581675212846773260735048463035731295933665774878756867438216333087612568255920099225606449636174917748219151604874389179042763028189722829547156292367378846262050977959118250467158805586894833765630887185672565593856604289860222358461263832417939511197431279647583061788353197499269542053573140238607389058059533350222151257536785220649149559681) := by simp only [q11LiteralS005G012082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G012082FS48.s1 = N3.frac (-175528657709497280879806144647456581577748028128175387520605125820010400622670281497946775904523263147141013471337105663913943981133357370159569016837929763793750379476779237145155716320574703277050940305658234102959230712256976679059095001400873594599266195247316881131729622499190689831366265898327677723666484452839228458816898701737736475447364177749817585450563212264423112857702049125190479043014477861573208223744975984479787371852062955453508673839164952513435236629268715978854302233741926967231943602185778810313762684591680150341453155058977077520670288406109364850418944939776235948529118507029322211554258503013258836940350018606172935465089894785442263869108140485727792734765298816823029728140152424791162957472277269417502390186263392164383689482494765737293991059280326518485597929222104389849000177410755073775831913500000000) (1026712174343509151671673720092768974696734106421474696319391182233637289179891505891289341122770745077707552765311160571781947320616649649966063234776458660345967422703079196792863157770732463942464071919465568519009689489020395129375841956104397481078511701875370603110150286968978554689785939150494336034471852209005822666700732196767754461051580491353387481152228776998987545288364590318021780198614557366781423168705531300608002701580551245895759950849262274657512532868564242179526048986441816676619546013220819981447384235704578736773961434405818408844675608772276020206152759189257754903814093412874460006920446509678732700440832263161566721464859086558652945484720099920582364828763116877270453252255333106568534241350104347249928017427283238135190694656721543098112268826988814742182694938178079539551900529905369405953180352349683209) := by simp only [q11LiteralS005G012082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G012082FS48.v.lo = N3.frac (-204003934641) (1099511627776) := by simp only [q11LiteralS005G012082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G012082FS48.v.hi = N3.frac (-204003934561) (1099511627776) := by simp only [q11LiteralS005G012082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G012082FS48.d.lo = N3.frac (237083325769) (1099511627776) := by simp only [q11LiteralS005G012082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G012082FS48.d.hi = N3.frac (118541663331) (549755813888) := by simp only [q11LiteralS005G012082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G012082P00.g.lo = N3.frac (25469500171) (274877906944) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G012082P00.g.hi = N3.frac (6367375043) (68719476736) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G012082P00.l.lo = N3.frac (130174576081) (549755813888) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G012082P00.l.hi = N3.frac (65087288041) (274877906944) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G012082P00.a.lo = N3.frac (540393614815) (1099511627776) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G012082P00.a.hi = N3.frac (540393614817) (1099511627776) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G012082PE.getD 0 dflt).g.lo = q11EdgeS005G012082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G012082PE.getD 0 dflt).g.lo = N3.frac (25469500171) (274877906944) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G012082PE.getD 0 dflt).g.hi = q11EdgeS005G012082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G012082PE.getD 0 dflt).g.hi = N3.frac (6367375043) (68719476736) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G012082PE.getD 0 dflt).l.lo = q11EdgeS005G012082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G012082PE.getD 0 dflt).l.lo = N3.frac (130174576081) (549755813888) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G012082PE.getD 0 dflt).l.hi = q11EdgeS005G012082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G012082PE.getD 0 dflt).l.hi = N3.frac (65087288041) (274877906944) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G012082PE.getD 0 dflt).a.lo = q11EdgeS005G012082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G012082PE.getD 0 dflt).a.lo = N3.frac (540393614815) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G012082PE.getD 0 dflt).a.hi = q11EdgeS005G012082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G012082PE.getD 0 dflt).a.hi = N3.frac (540393614817) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-199648164530550000 : Int) * 1 < (0 : Int) * 160071966318423689 := by decide +kernel
  have hBridge38 : q11EdgeS005G012082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (74324741658815488273154048 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-199648164530550000 : Int) * (65087288041 : Int) * (74324741658815488273154048 : Int) = (-21950266202123086814446875 : Int) * 160071966318423689 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) = N3.frac (-21950266202123086814446875) (74324741658815488273154048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-199648164530550000 : Int) * (130174576081 : Int) * (5500030882752346132213399552 : Int) = (-1624319698944630413985909375 : Int) * 160071966318423689 * 549755813888 := by decide +kernel
  have hBridge48 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) = N3.frac (-1624319698944630413985909375) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (32014393263684737800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-8031480286919024781 : Int) * 1 < (0 : Int) * 32014393263684737800 := by decide +kernel
  have hBridge52 : q11EdgeS005G012082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-8031480286919024781 : Int) * (540393614817 : Int) * (35200197649615015246165757132800 : Int) = (-4340160664579648121172991780077 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi) = N3.frac (-4340160664579648121172991780077) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-8031480286919024781 : Int) * (540393614815 : Int) * (7040039529923003049233151426560 : Int) = (-868032132912717032119830746103 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo) = N3.frac (-868032132912717032119830746103) (7040039529923003049233151426560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (74324741658815488273154048 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-21950266202123086814446875 : Int) * 35200197649615015246165757132800 + (-4340160664579648121172991780077 : Int) * 74324741658815488273154048) * (35200197649615015246165757132800 : Int) = (-14735806737905142036495031780077 : Int) * 74324741658815488273154048 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) = N3.frac (-14735806737905142036495031780077) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-1624319698944630413985909375 : Int) * 7040039529923003049233151426560 + (-868032132912717032119830746103 : Int) * 5500030882752346132213399552) * (7040039529923003049233151426560 : Int) = (-2947161347561843962021794746103 : Int) * 5500030882752346132213399552 * 7040039529923003049233151426560 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) = N3.frac (-2947161347561843962021794746103) (7040039529923003049233151426560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G012082P01.g.lo = N3.frac (36199378633) (549755813888) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G012082P01.g.hi = N3.frac (72398757295) (1099511627776) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G012082P01.l.lo = N3.frac (424975463251) (2199023255552) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G012082P01.l.hi = N3.frac (212487731679) (1099511627776) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G012082P01.a.lo = N3.frac (440378297875) (1099511627776) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G012082P01.a.hi = N3.frac (440378297877) (1099511627776) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G012082PE.getD 1 dflt).g.lo = q11EdgeS005G012082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G012082PE.getD 1 dflt).g.lo = N3.frac (36199378633) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G012082PE.getD 1 dflt).g.hi = q11EdgeS005G012082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G012082PE.getD 1 dflt).g.hi = N3.frac (72398757295) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G012082PE.getD 1 dflt).l.lo = q11EdgeS005G012082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G012082PE.getD 1 dflt).l.lo = N3.frac (424975463251) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G012082PE.getD 1 dflt).l.hi = q11EdgeS005G012082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G012082PE.getD 1 dflt).l.hi = N3.frac (212487731679) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G012082PE.getD 1 dflt).a.lo = q11EdgeS005G012082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G012082PE.getD 1 dflt).a.lo = N3.frac (440378297875) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G012082PE.getD 1 dflt).a.hi = q11EdgeS005G012082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G012082PE.getD 1 dflt).a.hi = N3.frac (440378297877) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (297298966635261953092616192 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-199648164530550000 : Int) * (212487731679 : Int) * (297298966635261953092616192 : Int) = (-71660110836101948307928125 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) = N3.frac (-71660110836101948307928125) (297298966635261953092616192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-199648164530550000 : Int) * (424975463251 : Int) * (22000123531009384528853598208 : Int) = (-5302848200536397074488628125 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) = N3.frac (-5302848200536397074488628125) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-8031480286919024781 : Int) * (440378297877 : Int) * (35200197649615015246165757132800 : Int) = (-3536889618186079721585562689937 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi) = N3.frac (-3536889618186079721585562689937) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1408007905984600609846630285312 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-8031480286919024781 : Int) * (440378297875 : Int) * (1408007905984600609846630285312 : Int) = (-141475584726800670440468985615 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo) = N3.frac (-141475584726800670440468985615) (1408007905984600609846630285312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (297298966635261953092616192 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-71660110836101948307928125 : Int) * 35200197649615015246165757132800 + (-3536889618186079721585562689937 : Int) * 297298966635261953092616192) * (35200197649615015246165757132800 : Int) = (-12021446741180550401244252689937 : Int) * 297298966635261953092616192 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) = N3.frac (-12021446741180550401244252689937) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (1408007905984600609846630285312 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (1408007905984600609846630285312 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-5302848200536397074488628125 : Int) * 1408007905984600609846630285312 + (-141475584726800670440468985615 : Int) * 22000123531009384528853598208) * (1408007905984600609846630285312 : Int) = (-480857869561130083207741185615 : Int) * 22000123531009384528853598208 * 1408007905984600609846630285312 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) = N3.frac (-480857869561130083207741185615) (1408007905984600609846630285312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G012082P02.g.lo = N3.frac (24208773215) (549755813888) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G012082P02.g.hi = N3.frac (24208773355) (549755813888) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G012082P02.l.lo = N3.frac (172751412245) (1099511627776) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G012082P02.l.hi = N3.frac (86375706519) (549755813888) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G012082P02.a.lo = N3.frac (332042878065) (1099511627776) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G012082P02.a.hi = N3.frac (332042878067) (1099511627776) := by simp only [q11EdgeS005G012082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G012082PE.getD 2 dflt).g.lo = q11EdgeS005G012082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G012082PE.getD 2 dflt).g.lo = N3.frac (24208773215) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G012082PE.getD 2 dflt).g.hi = q11EdgeS005G012082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G012082PE.getD 2 dflt).g.hi = N3.frac (24208773355) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G012082PE.getD 2 dflt).l.lo = q11EdgeS005G012082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G012082PE.getD 2 dflt).l.lo = N3.frac (172751412245) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G012082PE.getD 2 dflt).l.hi = q11EdgeS005G012082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G012082PE.getD 2 dflt).l.hi = N3.frac (86375706519) (549755813888) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G012082PE.getD 2 dflt).a.lo = q11EdgeS005G012082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G012082PE.getD 2 dflt).a.lo = N3.frac (332042878065) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G012082PE.getD 2 dflt).a.hi = q11EdgeS005G012082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G012082PE.getD 2 dflt).a.hi = N3.frac (332042878067) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-199648164530550000 : Int) * (86375706519 : Int) * (5500030882752346132213399552 : Int) = (-1077796954159238263103465625 : Int) * 160071966318423689 * 549755813888 := by decide +kernel
  have hBridge143 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) = N3.frac (-1077796954159238263103465625) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-199648164530550000 : Int) * (172751412245 : Int) * (11000061765504692264426799104 : Int) = (-2155593898423414371661546875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) = N3.frac (-2155593898423414371661546875) (11000061765504692264426799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-8031480286919024781 : Int) * (332042878067 : Int) * (35200197649615015246165757132800 : Int) = (-2666795829606967920460134378327 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi) = N3.frac (-2666795829606967920460134378327) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-8031480286919024781 : Int) * (332042878065 : Int) * (7040039529923003049233151426560 : Int) = (-533359165918180991977259265753 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo) = N3.frac (-533359165918180991977259265753) (7040039529923003049233151426560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-1077796954159238263103465625 : Int) * 35200197649615015246165757132800 + (-2666795829606967920460134378327 : Int) * 5500030882752346132213399552) * (35200197649615015246165757132800 : Int) = (-9564696336226092804322314378327 : Int) * 5500030882752346132213399552 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) = N3.frac (-9564696336226092804322314378327) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (190271338646567649979274362880 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-2155593898423414371661546875 : Int) * 7040039529923003049233151426560 + (-533359165918180991977259265753 : Int) * 11000061765504692264426799104) * (190271338646567649979274362880 : Int) = (-51701061105653140265963493669 : Int) * 11000061765504692264426799104 * 7040039529923003049233151426560 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) = N3.frac (-51701061105653140265963493669) (190271338646567649979274362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G012082P03.g.lo = N3.frac (28781231867) (1099511627776) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G012082P03.g.hi = N3.frac (112426687) (4294967296) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G012082P03.l.lo = N3.frac (286633983403) (2199023255552) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G012082P03.l.hi = N3.frac (286633983417) (2199023255552) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G012082P03.a.lo = N3.frac (216647942097) (1099511627776) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G012082P03.a.hi = N3.frac (216647942099) (1099511627776) := by simp only [q11EdgeS005G012082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G012082PE.getD 3 dflt).g.lo = q11EdgeS005G012082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G012082PE.getD 3 dflt).g.lo = N3.frac (28781231867) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G012082PE.getD 3 dflt).g.hi = q11EdgeS005G012082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G012082PE.getD 3 dflt).g.hi = N3.frac (112426687) (4294967296) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G012082PE.getD 3 dflt).l.lo = q11EdgeS005G012082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G012082PE.getD 3 dflt).l.lo = N3.frac (286633983403) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G012082PE.getD 3 dflt).l.hi = q11EdgeS005G012082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G012082PE.getD 3 dflt).l.hi = N3.frac (286633983417) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G012082PE.getD 3 dflt).a.lo = q11EdgeS005G012082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G012082PE.getD 3 dflt).a.lo = N3.frac (216647942097) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G012082PE.getD 3 dflt).a.hi = q11EdgeS005G012082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G012082PE.getD 3 dflt).a.hi = N3.frac (216647942099) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-199648164530550000 : Int) * (286633983417 : Int) * (22000123531009384528853598208 : Int) = (-3576621792580259768118084375 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) = N3.frac (-3576621792580259768118084375) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-199648164530550000 : Int) * (286633983403 : Int) * (22000123531009384528853598208 : Int) = (-3576621792405567624153853125 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) = N3.frac (-3576621792405567624153853125) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-8031480286919024781 : Int) * (216647942099 : Int) * (35200197649615015246165757132800 : Int) = (-1740003676169692787855634155319 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi) = N3.frac (-1740003676169692787855634155319) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-8031480286919024781 : Int) * (216647942097 : Int) * (35200197649615015246165757132800 : Int) = (-1740003676153629827281796105757 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo) = N3.frac (-1740003676153629827281796105757) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-3576621792580259768118084375 : Int) * 35200197649615015246165757132800 + (-1740003676169692787855634155319 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-7462598544298108416844569155319 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) = N3.frac (-7462598544298108416844569155319) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-3576621792405567624153853125 : Int) * 35200197649615015246165757132800 + (-1740003676153629827281796105757 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-7462598544002538025927961105757 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) = N3.frac (-7462598544002538025927961105757) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G012082P04.g.lo = N3.frac (1510052199) (137438953472) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G012082P04.g.hi = N3.frac (3020104399) (274877906944) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G012082P04.l.lo = N3.frac (252098756615) (2199023255552) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G012082P04.l.hi = N3.frac (63024689155) (549755813888) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G012082P04.a.lo = N3.frac (96226299853) (1099511627776) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G012082P04.a.hi = N3.frac (96226299855) (1099511627776) := by simp only [q11EdgeS005G012082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G012082PE.getD 4 dflt).g.lo = q11EdgeS005G012082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G012082PE.getD 4 dflt).g.lo = N3.frac (1510052199) (137438953472) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G012082PE.getD 4 dflt).g.hi = q11EdgeS005G012082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G012082PE.getD 4 dflt).g.hi = N3.frac (3020104399) (274877906944) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G012082PE.getD 4 dflt).l.lo = q11EdgeS005G012082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G012082PE.getD 4 dflt).l.lo = N3.frac (252098756615) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G012082PE.getD 4 dflt).l.hi = q11EdgeS005G012082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G012082PE.getD 4 dflt).l.hi = N3.frac (63024689155) (549755813888) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G012082PE.getD 4 dflt).a.lo = q11EdgeS005G012082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G012082PE.getD 4 dflt).a.lo = N3.frac (96226299853) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G012082PE.getD 4 dflt).a.hi = q11EdgeS005G012082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G012082PE.getD 4 dflt).a.hi = N3.frac (96226299855) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-199648164530550000 : Int) * (63024689155 : Int) * (5500030882752346132213399552 : Int) = (-786422719369013140699078125 : Int) * 160071966318423689 * 549755813888 := by decide +kernel
  have hBridge239 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) = N3.frac (-786422719369013140699078125) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-199648164530550000 : Int) * (252098756615 : Int) * (22000123531009384528853598208 : Int) = (-3145690877413662511380515625 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) = N3.frac (-3145690877413662511380515625) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-8031480286919024781 : Int) * (96226299855 : Int) * (7040039529923003049233151426560 : Int) = (-154567926073718302536136341351 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi) = N3.frac (-154567926073718302536136341351) (7040039529923003049233151426560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-8031480286919024781 : Int) * (96226299853 : Int) * (35200197649615015246165757132800 : Int) = (-772839630352528552106843657193 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo) = N3.frac (-772839630352528552106843657193) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-786422719369013140699078125 : Int) * 7040039529923003049233151426560 + (-154567926073718302536136341351 : Int) * 5500030882752346132213399552) * (7040039529923003049233151426560 : Int) = (-1161189006866055122630956341351 : Int) * 5500030882752346132213399552 * 7040039529923003049233151426560 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) = N3.frac (-1161189006866055122630956341351) (7040039529923003049233151426560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-3145690877413662511380515625 : Int) * 35200197649615015246165757132800 + (-772839630352528552106843657193 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-5805945034214388570315668657193 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) = N3.frac (-5805945034214388570315668657193) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G012082P05.g.lo = N3.frac (-1644795991) (549755813888) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G012082P05.g.hi = N3.frac (-1644795989) (549755813888) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G012082P05.l.lo = N3.frac (122153729683) (1099511627776) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G012082P05.l.hi = N3.frac (122153729685) (1099511627776) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G012082P05.a.lo = N3.frac (-26545334431) (1099511627776) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G012082P05.a.hi = N3.frac (-26545334429) (1099511627776) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G012082PE.getD 5 dflt).g.lo = q11EdgeS005G012082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G012082PE.getD 5 dflt).g.lo = N3.frac (-1644795991) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G012082PE.getD 5 dflt).g.hi = q11EdgeS005G012082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G012082PE.getD 5 dflt).g.hi = N3.frac (-1644795989) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G012082PE.getD 5 dflt).l.lo = q11EdgeS005G012082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G012082PE.getD 5 dflt).l.lo = N3.frac (122153729683) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G012082PE.getD 5 dflt).l.hi = q11EdgeS005G012082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G012082PE.getD 5 dflt).l.hi = N3.frac (122153729685) (1099511627776) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G012082PE.getD 5 dflt).a.lo = q11EdgeS005G012082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G012082PE.getD 5 dflt).a.lo = N3.frac (-26545334431) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G012082PE.getD 5 dflt).a.hi = q11EdgeS005G012082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G012082PE.getD 5 dflt).a.hi = N3.frac (-26545334429) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-199648164530550000 : Int) * (122153729685 : Int) * (11000061765504692264426799104 : Int) = (-1524235495135700601523546875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge287 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) = N3.frac (-1524235495135700601523546875) (11000061765504692264426799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-199648164530550000 : Int) * (122153729683 : Int) * (11000061765504692264426799104 : Int) = (-1524235495110744580957228125 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) = N3.frac (-1524235495110744580957228125) (11000061765504692264426799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-8031480286919024781 : Int) * (-26545334429 : Int) * (35200197649615015246165757132800 : Int) = (213198330176186386854183485049 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi) = N3.frac (213198330176186386854183485049) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-8031480286919024781 : Int) * (-26545334431 : Int) * (35200197649615015246165757132800 : Int) = (213198330192249347428021534611 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo) = N3.frac (213198330192249347428021534611) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-1524235495135700601523546875 : Int) * 35200197649615015246165757132800 + (213198330176186386854183485049 : Int) * 11000061765504692264426799104) * (35200197649615015246165757132800 : Int) = (-4664355254258055538021166514951 : Int) * 11000061765504692264426799104 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) = N3.frac (-4664355254258055538021166514951) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-1524235495110744580957228125 : Int) * 35200197649615015246165757132800 + (213198330192249347428021534611 : Int) * 11000061765504692264426799104) * (35200197649615015246165757132800 : Int) = (-4664355254162133311635108465389 : Int) * 11000061765504692264426799104 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) = N3.frac (-4664355254162133311635108465389) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G012082P06.g.lo = N3.frac (-9514211401) (549755813888) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G012082P06.g.hi = N3.frac (-9514211399) (549755813888) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G012082P06.l.lo = N3.frac (32978502363) (274877906944) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G012082P06.l.hi = N3.frac (263828018911) (2199023255552) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G012082P06.a.lo = N3.frac (-74330580217) (549755813888) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G012082P06.a.hi = N3.frac (-148661160431) (1099511627776) := by simp only [q11EdgeS005G012082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G012082PE.getD 6 dflt).g.lo = q11EdgeS005G012082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G012082PE.getD 6 dflt).g.lo = N3.frac (-9514211401) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G012082PE.getD 6 dflt).g.hi = q11EdgeS005G012082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G012082PE.getD 6 dflt).g.hi = N3.frac (-9514211399) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G012082PE.getD 6 dflt).l.lo = q11EdgeS005G012082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G012082PE.getD 6 dflt).l.lo = N3.frac (32978502363) (274877906944) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G012082PE.getD 6 dflt).l.hi = q11EdgeS005G012082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G012082PE.getD 6 dflt).l.hi = N3.frac (263828018911) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G012082PE.getD 6 dflt).a.lo = q11EdgeS005G012082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G012082PE.getD 6 dflt).a.lo = N3.frac (-74330580217) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G012082PE.getD 6 dflt).a.hi = q11EdgeS005G012082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G012082PE.getD 6 dflt).a.hi = N3.frac (-148661160431) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-199648164530550000 : Int) * (263828018911 : Int) * (22000123531009384528853598208 : Int) = (-3292048732957024052326940625 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) = N3.frac (-3292048732957024052326940625) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (2750015441376173066106699776 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-199648164530550000 : Int) * (32978502363 : Int) * (2750015441376173066106699776 : Int) = (-411506091608709747543103125 : Int) * 160071966318423689 * 274877906944 := by decide +kernel
  have hBridge340 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) = N3.frac (-411506091608709747543103125) (2750015441376173066106699776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-8031480286919024781 : Int) * (-148661160431 : Int) * (35200197649615015246165757132800 : Int) = (1193969179432083053674305640611 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi) = N3.frac (1193969179432083053674305640611) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-8031480286919024781 : Int) * (-74330580217 : Int) * (17600098824807507623082878566400 : Int) = (596984589728088747267531357477 : Int) * 32014393263684737800 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo) = N3.frac (596984589728088747267531357477) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-3292048732957024052326940625 : Int) * 35200197649615015246165757132800 + (1193969179432083053674305640611 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-4073308793299155430048799359389 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) = N3.frac (-4073308793299155430048799359389) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (2750015441376173066106699776 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-411506091608709747543103125 : Int) * 17600098824807507623082878566400 + (596984589728088747267531357477 : Int) * 2750015441376173066106699776) * (17600098824807507623082878566400 : Int) = (-2036654396567653637008328642523 : Int) * 2750015441376173066106699776 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) = N3.frac (-2036654396567653637008328642523) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G012082P07.g.lo = N3.frac (-1150280543) (34359738368) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G012082P07.g.hi = N3.frac (-36808977367) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G012082P07.l.lo = N3.frac (154627265365) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G012082P07.l.hi = N3.frac (154627265383) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G012082P07.a.lo = N3.frac (-267209049359) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G012082P07.a.hi = N3.frac (-267209049357) (1099511627776) := by simp only [q11EdgeS005G012082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G012082PE.getD 7 dflt).g.lo = q11EdgeS005G012082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G012082PE.getD 7 dflt).g.lo = N3.frac (-1150280543) (34359738368) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G012082PE.getD 7 dflt).g.hi = q11EdgeS005G012082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G012082PE.getD 7 dflt).g.hi = N3.frac (-36808977367) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G012082PE.getD 7 dflt).l.lo = q11EdgeS005G012082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G012082PE.getD 7 dflt).l.lo = N3.frac (154627265365) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G012082PE.getD 7 dflt).l.hi = q11EdgeS005G012082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G012082PE.getD 7 dflt).l.hi = N3.frac (154627265383) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G012082PE.getD 7 dflt).a.lo = q11EdgeS005G012082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G012082PE.getD 7 dflt).a.lo = N3.frac (-267209049359) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G012082PE.getD 7 dflt).a.hi = q11EdgeS005G012082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G012082PE.getD 7 dflt).a.hi = N3.frac (-267209049357) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-199648164530550000 : Int) * (154627265383 : Int) * (11000061765504692264426799104 : Int) = (-1929440607505887653809415625 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) = N3.frac (-1929440607505887653809415625) (11000061765504692264426799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-199648164530550000 : Int) * (154627265365 : Int) * (11000061765504692264426799104 : Int) = (-1929440607281283468712546875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) = N3.frac (-1929440607281283468712546875) (11000061765504692264426799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-8031480286919024781 : Int) * (-267209049357 : Int) * (35200197649615015246165757132800 : Int) = (2146084212397118214168535115817 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi) = N3.frac (2146084212397118214168535115817) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-8031480286919024781 : Int) * (-267209049359 : Int) * (35200197649615015246165757132800 : Int) = (2146084212413181174742373165379 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo) = N3.frac (2146084212413181174742373165379) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-1929440607505887653809415625 : Int) * 35200197649615015246165757132800 + (2146084212397118214168535115817 : Int) * 11000061765504692264426799104) * (35200197649615015246165757132800 : Int) = (-4028125731621722278021594884183 : Int) * 11000061765504692264426799104 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)) = N3.frac (-4028125731621722278021594884183) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-1929440607281283468712546875 : Int) * 35200197649615015246165757132800 + (2146084212413181174742373165379 : Int) * 11000061765504692264426799104) * (35200197649615015246165757132800 : Int) = (-4028125730886925925137776834621 : Int) * 11000061765504692264426799104 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)) = N3.frac (-4028125730886925925137776834621) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G012082P08.g.lo = N3.frac (-58161911841) (1099511627776) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G012082P08.g.hi = N3.frac (-29080955861) (549755813888) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G012082P08.l.lo = N3.frac (377526930661) (2199023255552) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G012082P08.l.hi = N3.frac (11797716601) (68719476736) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G012082P08.a.lo = N3.frac (-379761751609) (1099511627776) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G012082P08.a.hi = N3.frac (-189880875803) (549755813888) := by simp only [q11EdgeS005G012082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G012082PE.getD 8 dflt).g.lo = q11EdgeS005G012082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G012082PE.getD 8 dflt).g.lo = N3.frac (-58161911841) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G012082PE.getD 8 dflt).g.hi = q11EdgeS005G012082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G012082PE.getD 8 dflt).g.hi = N3.frac (-29080955861) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G012082PE.getD 8 dflt).l.lo = q11EdgeS005G012082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G012082PE.getD 8 dflt).l.lo = N3.frac (377526930661) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G012082PE.getD 8 dflt).l.hi = q11EdgeS005G012082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G012082PE.getD 8 dflt).l.hi = N3.frac (11797716601) (68719476736) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G012082PE.getD 8 dflt).a.lo = q11EdgeS005G012082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G012082PE.getD 8 dflt).a.lo = N3.frac (-379761751609) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G012082PE.getD 8 dflt).a.hi = q11EdgeS005G012082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G012082PE.getD 8 dflt).a.hi = N3.frac (-189880875803) (549755813888) := hBridge425.trans hBridge414
  have hInt427 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (687503860344043266526674944 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-199648164530550000 : Int) * (11797716601 : Int) * (687503860344043266526674944 : Int) = (-147212029065078069166284375 : Int) * 160071966318423689 * 68719476736 := by decide +kernel
  have hBridge431 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) = N3.frac (-147212029065078069166284375) (687503860344043266526674944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-199648164530550000 : Int) * (377526930661 : Int) * (22000123531009384528853598208 : Int) = (-4710784922957554341637096875 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) = N3.frac (-4710784922957554341637096875) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-8031480286919024781 : Int) * (-189880875803 : Int) * (17600098824807507623082878566400 : Int) = (1525024510874714149958940274143 : Int) * 32014393263684737800 * 549755813888 := by decide +kernel
  have hBridge441 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi) = N3.frac (1525024510874714149958940274143) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-8031480286919024781 : Int) * (-379761751609 : Int) * (35200197649615015246165757132800 : Int) = (3050049021773522740778637622629 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo) = N3.frac (3050049021773522740778637622629) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (687503860344043266526674944 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-147212029065078069166284375 : Int) * 17600098824807507623082878566400 + (1525024510874714149958940274143 : Int) * 687503860344043266526674944) * (17600098824807507623082878566400 : Int) = (-2243603433191284420697939725857 : Int) * 687503860344043266526674944 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi)) = N3.frac (-2243603433191284420697939725857) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-4710784922957554341637096875 : Int) * 35200197649615015246165757132800 + (3050049021773522740778637622629 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-4487206854958564205840717377371 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo)) = N3.frac (-4487206854958564205840717377371) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G012082F00.g.lo = N3.frac (427377761031) (1099511627776) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G012082F00.g.hi = N3.frac (427377761047) (1099511627776) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G012082F00.l.lo = N3.frac (9621848533) (17179869184) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G012082F00.l.hi = N3.frac (1231596612243) (2199023255552) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G012082F00.a.lo = N3.frac (966214409107) (1099511627776) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G012082F00.a.hi = N3.frac (966214409109) (1099511627776) := by simp only [q11EdgeS005G012082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G012082FE.getD 0 dflt).g.lo = q11EdgeS005G012082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G012082FE.getD 0 dflt).g.lo = N3.frac (427377761031) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G012082FE.getD 0 dflt).g.hi = q11EdgeS005G012082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G012082FE.getD 0 dflt).g.hi = N3.frac (427377761047) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G012082FE.getD 0 dflt).l.lo = q11EdgeS005G012082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G012082FE.getD 0 dflt).l.lo = N3.frac (9621848533) (17179869184) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G012082FE.getD 0 dflt).l.hi = q11EdgeS005G012082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G012082FE.getD 0 dflt).l.hi = N3.frac (1231596612243) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G012082FE.getD 0 dflt).a.lo = q11EdgeS005G012082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G012082FE.getD 0 dflt).a.lo = N3.frac (966214409107) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G012082FE.getD 0 dflt).a.hi = q11EdgeS005G012082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G012082FE.getD 0 dflt).a.hi = N3.frac (966214409109) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-199648164530550000 : Int) * (1231596612243 : Int) * (22000123531009384528853598208 : Int) = (-15367875192272403404845228125 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) = N3.frac (-15367875192272403404845228125) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (171875965086010816631668736 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-199648164530550000 : Int) * (9621848533 : Int) * (171875965086010816631668736 : Int) = (-120061524937775946948946875 : Int) * 160071966318423689 * 17179869184 := by decide +kernel
  have hBridge484 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) = N3.frac (-120061524937775946948946875) (171875965086010816631668736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-8031480286919024781 : Int) * (966214409109 : Int) * (35200197649615015246165757132800 : Int) = (-7760131979696047310904443130129 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi) = N3.frac (-7760131979696047310904443130129) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-8031480286919024781 : Int) * (966214409107 : Int) * (35200197649615015246165757132800 : Int) = (-7760131979679984350330605080567 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo) = N3.frac (-7760131979679984350330605080567) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-15367875192272403404845228125 : Int) * 35200197649615015246165757132800 + (-7760131979696047310904443130129 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-32348732287331892758656808130129 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)) = N3.frac (-32348732287331892758656808130129) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (171875965086010816631668736 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-120061524937775946948946875 : Int) * 35200197649615015246165757132800 + (-7760131979679984350330605080567 : Int) * 171875965086010816631668736) * (35200197649615015246165757132800 : Int) = (-32348732286936498285474925080567 : Int) * 171875965086010816631668736 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)) = N3.frac (-32348732286936498285474925080567) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G012082F01.g.lo = N3.frac (317343824133) (274877906944) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G012082F01.g.hi = N3.frac (1269375296537) (1099511627776) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G012082F01.l.lo = N3.frac (2101403353315) (2199023255552) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G012082F01.l.hi = N3.frac (2101403353317) (2199023255552) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G012082F01.a.lo = N3.frac (1238818716099) (1099511627776) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G012082F01.a.hi = N3.frac (1238818716101) (1099511627776) := by simp only [q11EdgeS005G012082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G012082FE.getD 1 dflt).g.lo = q11EdgeS005G012082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G012082FE.getD 1 dflt).g.lo = N3.frac (317343824133) (274877906944) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G012082FE.getD 1 dflt).g.hi = q11EdgeS005G012082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G012082FE.getD 1 dflt).g.hi = N3.frac (1269375296537) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G012082FE.getD 1 dflt).l.lo = q11EdgeS005G012082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G012082FE.getD 1 dflt).l.lo = N3.frac (2101403353315) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G012082FE.getD 1 dflt).l.hi = q11EdgeS005G012082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G012082FE.getD 1 dflt).l.hi = N3.frac (2101403353317) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G012082FE.getD 1 dflt).a.lo = q11EdgeS005G012082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G012082FE.getD 1 dflt).a.lo = N3.frac (1238818716099) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G012082FE.getD 1 dflt).a.hi = q11EdgeS005G012082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G012082FE.getD 1 dflt).a.hi = N3.frac (1238818716101) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-199648164530550000 : Int) * (2101403353317 : Int) * (22000123531009384528853598208 : Int) = (-26221332651755119318145896875 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) = N3.frac (-26221332651755119318145896875) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-199648164530550000 : Int) * (2101403353315 : Int) * (22000123531009384528853598208 : Int) = (-26221332651730163297579578125 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) = N3.frac (-26221332651730163297579578125) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-8031480286919024781 : Int) * (1238818716101 : Int) * (35200197649615015246165757132800 : Int) = (-9949548097431517384149422698881 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi) = N3.frac (-9949548097431517384149422698881) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-8031480286919024781 : Int) * (1238818716099 : Int) * (35200197649615015246165757132800 : Int) = (-9949548097415454423575584649319 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo) = N3.frac (-9949548097415454423575584649319) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-26221332651755119318145896875 : Int) * 35200197649615015246165757132800 + (-9949548097431517384149422698881 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-51903680340239708293182857698881 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) = N3.frac (-51903680340239708293182857698881) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-26221332651730163297579578125 : Int) * 35200197649615015246165757132800 + (-9949548097415454423575584649319 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-51903680340183715699702909649319 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) = N3.frac (-51903680340183715699702909649319) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G012082F02.g.lo = N3.frac (2495242291029) (1099511627776) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G012082F02.g.hi = N3.frac (2495242291049) (1099511627776) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G012082F02.l.lo = N3.frac (2773309713259) (2199023255552) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G012082F02.l.hi = N3.frac (2773309713269) (2199023255552) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G012082F02.a.lo = N3.frac (171624273445) (137438953472) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G012082F02.a.hi = N3.frac (686497093781) (549755813888) := by simp only [q11EdgeS005G012082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G012082FE.getD 2 dflt).g.lo = q11EdgeS005G012082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G012082FE.getD 2 dflt).g.lo = N3.frac (2495242291029) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G012082FE.getD 2 dflt).g.hi = q11EdgeS005G012082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G012082FE.getD 2 dflt).g.hi = N3.frac (2495242291049) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G012082FE.getD 2 dflt).l.lo = q11EdgeS005G012082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G012082FE.getD 2 dflt).l.lo = N3.frac (2773309713259) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G012082FE.getD 2 dflt).l.hi = q11EdgeS005G012082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G012082FE.getD 2 dflt).l.hi = N3.frac (2773309713269) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G012082FE.getD 2 dflt).a.lo = q11EdgeS005G012082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G012082FE.getD 2 dflt).a.lo = N3.frac (171624273445) (137438953472) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G012082FE.getD 2 dflt).a.hi = q11EdgeS005G012082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G012082FE.getD 2 dflt).a.hi = N3.frac (686497093781) (549755813888) := hBridge569.trans hBridge558
  have hInt571 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-199648164530550000 : Int) * (2773309713269 : Int) * (22000123531009384528853598208 : Int) = (-34605387120556359780679246875 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) = N3.frac (-34605387120556359780679246875) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-199648164530550000 : Int) * (2773309713259 : Int) * (22000123531009384528853598208 : Int) = (-34605387120431579677847653125 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) = N3.frac (-34605387120431579677847653125) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-8031480286919024781 : Int) * (686497093781 : Int) * (17600098824807507623082878566400 : Int) = (-5513587875729302542635219986961 : Int) * 32014393263684737800 * 549755813888 := by decide +kernel
  have hBridge585 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi) = N3.frac (-5513587875729302542635219986961) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (880004941240375381154143928320 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-8031480286919024781 : Int) * (171624273445 : Int) * (880004941240375381154143928320 : Int) = (-275679393786063553117415048109 : Int) * 32014393263684737800 * 137438953472 := by decide +kernel
  have hBridge590 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo) = N3.frac (-275679393786063553117415048109) (880004941240375381154143928320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-34605387120556359780679246875 : Int) * 17600098824807507623082878566400 + (-5513587875729302542635219986961 : Int) * 22000123531009384528853598208) * (17600098824807507623082878566400 : Int) = (-33197897572174390367178617486961 : Int) * 22000123531009384528853598208 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)) = N3.frac (-33197897572174390367178617486961) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (880004941240375381154143928320 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (880004941240375381154143928320 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-34605387120431579677847653125 : Int) * 880004941240375381154143928320 + (-275679393786063553117415048109 : Int) * 22000123531009384528853598208) * (880004941240375381154143928320 : Int) = (-1659894878603326740231321173109 : Int) * 22000123531009384528853598208 * 880004941240375381154143928320 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)) = N3.frac (-1659894878603326740231321173109) (880004941240375381154143928320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G012082F03.g.lo = N3.frac (251185797597) (68719476736) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G012082F03.g.hi = N3.frac (2009486380783) (549755813888) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G012082F03.l.lo = N3.frac (103195096799) (68719476736) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G012082F03.l.hi = N3.frac (3302243097573) (2199023255552) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G012082F03.a.lo = N3.frac (1450582485087) (1099511627776) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G012082F03.a.hi = N3.frac (1450582485089) (1099511627776) := by simp only [q11EdgeS005G012082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G012082FE.getD 3 dflt).g.lo = q11EdgeS005G012082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G012082FE.getD 3 dflt).g.lo = N3.frac (251185797597) (68719476736) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G012082FE.getD 3 dflt).g.hi = q11EdgeS005G012082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G012082FE.getD 3 dflt).g.hi = N3.frac (2009486380783) (549755813888) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G012082FE.getD 3 dflt).l.lo = q11EdgeS005G012082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G012082FE.getD 3 dflt).l.lo = N3.frac (103195096799) (68719476736) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G012082FE.getD 3 dflt).l.hi = q11EdgeS005G012082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G012082FE.getD 3 dflt).l.hi = N3.frac (3302243097573) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G012082FE.getD 3 dflt).a.lo = q11EdgeS005G012082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G012082FE.getD 3 dflt).a.lo = N3.frac (1450582485087) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G012082FE.getD 3 dflt).a.hi = q11EdgeS005G012082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G012082FE.getD 3 dflt).a.hi = N3.frac (1450582485089) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-199648164530550000 : Int) * (3302243097573 : Int) * (22000123531009384528853598208 : Int) = (-41205423329007961336834696875 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) = N3.frac (-41205423329007961336834696875) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (687503860344043266526674944 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-199648164530550000 : Int) * (103195096799 : Int) * (687503860344043266526674944 : Int) = (-1287669479029549102669340625 : Int) * 160071966318423689 * 68719476736 := by decide +kernel
  have hBridge628 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) = N3.frac (-1287669479029549102669340625) (687503860344043266526674944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-8031480286919024781 : Int) * (1450582485089 : Int) * (35200197649615015246165757132800 : Int) = (-11650324633542313706135353990509 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi) = N3.frac (-11650324633542313706135353990509) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-8031480286919024781 : Int) * (1450582485087 : Int) * (35200197649615015246165757132800 : Int) = (-11650324633526250745561515940947 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo) = N3.frac (-11650324633526250745561515940947) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-41205423329007961336834696875 : Int) * 35200197649615015246165757132800 + (-11650324633542313706135353990509 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-77579001959955051845070868990509 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)) = N3.frac (-77579001959955051845070868990509) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (687503860344043266526674944 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-1287669479029549102669340625 : Int) * 35200197649615015246165757132800 + (-11650324633526250745561515940947 : Int) * 687503860344043266526674944) * (35200197649615015246165757132800 : Int) = (-77579001959839164802231755940947 : Int) * 687503860344043266526674944 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)) = N3.frac (-77579001959839164802231755940947) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G012082F04.g.lo = N3.frac (5781406928049) (1099511627776) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G012082F04.g.hi = N3.frac (5781406928057) (1099511627776) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G012082F04.l.lo = N3.frac (3734124003991) (2199023255552) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G012082F04.l.hi = N3.frac (3734124003993) (2199023255552) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G012082F04.a.lo = N3.frac (1500681675111) (1099511627776) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G012082F04.a.hi = N3.frac (1500681675113) (1099511627776) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G012082FE.getD 4 dflt).g.lo = q11EdgeS005G012082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G012082FE.getD 4 dflt).g.lo = N3.frac (5781406928049) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G012082FE.getD 4 dflt).g.hi = q11EdgeS005G012082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G012082FE.getD 4 dflt).g.hi = N3.frac (5781406928057) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G012082FE.getD 4 dflt).l.lo = q11EdgeS005G012082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G012082FE.getD 4 dflt).l.lo = N3.frac (3734124003991) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G012082FE.getD 4 dflt).l.hi = q11EdgeS005G012082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G012082FE.getD 4 dflt).l.hi = N3.frac (3734124003993) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G012082FE.getD 4 dflt).a.lo = q11EdgeS005G012082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G012082FE.getD 4 dflt).a.lo = N3.frac (1500681675111) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G012082FE.getD 4 dflt).a.hi = q11EdgeS005G012082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G012082FE.getD 4 dflt).a.hi = N3.frac (1500681675113) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-199648164530550000 : Int) * (3734124003993 : Int) * (22000123531009384528853598208 : Int) = (-46594437720416913073155384375 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.hi) = N3.frac (-46594437720416913073155384375) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-199648164530550000 : Int) * (3734124003991 : Int) * (22000123531009384528853598208 : Int) = (-46594437720391957052589065625 : Int) * 160071966318423689 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.lo) = N3.frac (-46594437720391957052589065625) (22000123531009384528853598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-8031480286919024781 : Int) * (1500681675113 : Int) * (35200197649615015246165757132800 : Int) = (-12052695290610679970139437975253 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.hi) = N3.frac (-12052695290610679970139437975253) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-8031480286919024781 : Int) * (1500681675111 : Int) * (35200197649615015246165757132800 : Int) = (-12052695290594617009565599925691 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.lo) = N3.frac (-12052695290594617009565599925691) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-46594437720416913073155384375 : Int) * 35200197649615015246165757132800 + (-12052695290610679970139437975253 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-86603795643277740887188052975253 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.hi)) = N3.frac (-86603795643277740887188052975253) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (22000123531009384528853598208 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-46594437720391957052589065625 : Int) * 35200197649615015246165757132800 + (-12052695290594617009565599925691 : Int) * 22000123531009384528853598208) * (35200197649615015246165757132800 : Int) = (-86603795643221748293708104925691 : Int) * 22000123531009384528853598208 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.lo)) = N3.frac (-86603795643221748293708104925691) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G012082E0.g.lo = N3.frac (180585161153) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G012082E0.g.hi = N3.frac (180585161157) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G012082E0.l.lo = N3.frac (371979776933) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G012082E0.l.hi = N3.frac (185989888467) (549755813888) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G012082E0.a.lo = N3.frac (713895323597) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G012082E0.a.hi = N3.frac (713895323599) (1099511627776) := by simp only [q11EdgeS005G012082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-199648164530550000 : Int) * (185989888467 : Int) * (5500030882752346132213399552 : Int) = (-2320783740854891244635428125 : Int) * 160071966318423689 * 549755813888 := by decide +kernel
  have hBridge707 : (q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) = N3.frac (-2320783740854891244635428125) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-199648164530550000 : Int) * (371979776933 : Int) * (11000061765504692264426799104 : Int) = (-4641567481697304478987696875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge712 : (q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) = N3.frac (-4641567481697304478987696875) (11000061765504692264426799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-8031480286919024781 : Int) * (713895323599 : Int) * (35200197649615015246165757132800 : Int) = (-5733636218409046562741495106819 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi) = N3.frac (-5733636218409046562741495106819) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-8031480286919024781 : Int) * (713895323597 : Int) * (35200197649615015246165757132800 : Int) = (-5733636218392983602167657057257 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo) = N3.frac (-5733636218392983602167657057257) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-2320783740854891244635428125 : Int) * 35200197649615015246165757132800 + (-5733636218409046562741495106819 : Int) * 5500030882752346132213399552) * (35200197649615015246165757132800 : Int) = (-20586652159880350528408235106819 : Int) * 5500030882752346132213399552 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)) = N3.frac (-20586652159880350528408235106819) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (11000061765504692264426799104 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-4641567481697304478987696875 : Int) * 35200197649615015246165757132800 + (-5733636218392983602167657057257 : Int) * 11000061765504692264426799104) * (35200197649615015246165757132800 : Int) = (-20586652159824357934928287057257 : Int) * 11000061765504692264426799104 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)) = N3.frac (-20586652159824357934928287057257) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G012082E2.g.lo = N3.frac (-158007480711) (549755813888) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G012082E2.g.hi = N3.frac (-316014961413) (1099511627776) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G012082E2.l.lo = N3.frac (520016181097) (1099511627776) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G012082E2.l.hi = N3.frac (260008090551) (549755813888) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G012082E2.a.lo = N3.frac (-880414426073) (1099511627776) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G012082E2.a.hi = N3.frac (-880414426071) (1099511627776) := by simp only [q11EdgeS005G012082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-199648164530550000 : Int) * (260008090551 : Int) * (5500030882752346132213399552 : Int) = (-3244383627600011925364565625 : Int) * 160071966318423689 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.hi) = N3.frac (-3244383627600011925364565625) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (297298966635261953092616192 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-199648164530550000 : Int) * (520016181097 : Int) * (297298966635261953092616192 : Int) = (-175372087976692805386846875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.lo) = N3.frac (-175372087976692805386846875) (297298966635261953092616192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-8031480286919024781 : Int) * (-880414426071 : Int) * (35200197649615015246165757132800 : Int) = (7071031107308363611415141465451 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.hi) = N3.frac (7071031107308363611415141465451) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (32014393263684737800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-8031480286919024781 : Int) * (-880414426073 : Int) * (35200197649615015246165757132800 : Int) = (7071031107324426571988979515013 : Int) * 32014393263684737800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.lo) = N3.frac (7071031107324426571988979515013) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-3244383627600011925364565625 : Int) * 35200197649615015246165757132800 + (7071031107308363611415141465451 : Int) * 5500030882752346132213399552) * (35200197649615015246165757132800 : Int) = (-13693024109331712710918078534549 : Int) * 5500030882752346132213399552 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.hi)) = N3.frac (-13693024109331712710918078534549) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (297298966635261953092616192 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-175372087976692805386846875 : Int) * 35200197649615015246165757132800 + (7071031107324426571988979515013 : Int) * 297298966635261953092616192) * (35200197649615015246165757132800 : Int) = (-13693024109116001585813690484987 : Int) * 297298966635261953092616192 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.lo)) = N3.frac (-13693024109116001585813690484987) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (1408007905984600609846630285312 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (475678346616419124948185907200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-14735806737905142036495031780077 : Int) * 1408007905984600609846630285312 - (-480857869561130083207741185615 : Int) * 35200197649615015246165757132800) * (475678346616419124948185907200 : Int) = (-36680540525363377787858137023 : Int) * 35200197649615015246165757132800 * 1408007905984600609846630285312 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))) = N3.frac (-36680540525363377787858137023) (475678346616419124948185907200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-2947161347561843962021794746103 : Int) * 35200197649615015246165757132800 - (-12021446741180550401244252689937 : Int) * 7040039529923003049233151426560) * (17600098824807507623082878566400 : Int) = (-1357179998314334704432360520289 : Int) * 7040039529923003049233151426560 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))) = N3.frac (-1357179998314334704432360520289) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (475678346616419124948185907200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (14864948331763097654630809600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-36680540525363377787858137023 : Int) * (14864948331763097654630809600000000000000 : Int) = (-85587927892514548171668986387 : Int) * 93750000000 * 475678346616419124948185907200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)))) = N3.frac (-85587927892514548171668986387) (14864948331763097654630809600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (550003088275234613221339955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-1357179998314334704432360520289 : Int) * (550003088275234613221339955200000000000000 : Int) = (-3166753329400114310342174547341 : Int) * 93750000000 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)))) = N3.frac (-3166753329400114310342174547341) (550003088275234613221339955200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (14864948331763097654630809600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (14864948331763097654630809600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 14864948331763097654630809600000000000000 + (-85587927892514548171668986387 : Int) * 1) * (14864948331763097654630809600000000000000 : Int) = (-85587927892514548171668986387 : Int) * 1 * 14864948331763097654630809600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) = N3.frac (-85587927892514548171668986387) (14864948331763097654630809600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (550003088275234613221339955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (550003088275234613221339955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 550003088275234613221339955200000000000000 + (-3166753329400114310342174547341 : Int) * 1) * (550003088275234613221339955200000000000000 : Int) = (-3166753329400114310342174547341 : Int) * 1 * 550003088275234613221339955200000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) = N3.frac (-3166753329400114310342174547341) (550003088275234613221339955200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (190271338646567649979274362880 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (8800049412403753811541439283200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-12021446741180550401244252689937 : Int) * 190271338646567649979274362880 - (-51701061105653140265963493669 : Int) * 35200197649615015246165757132800) * (8800049412403753811541439283200 : Int) = (-614187609158679863010251590293 : Int) * 35200197649615015246165757132800 * 190271338646567649979274362880 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))) = N3.frac (-614187609158679863010251590293) (8800049412403753811541439283200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (1408007905984600609846630285312 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (1100006176550469226442679910400 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-480857869561130083207741185615 : Int) * 35200197649615015246165757132800 - (-9564696336226092804322314378327 : Int) * 1408007905984600609846630285312) * (1100006176550469226442679910400 : Int) = (-76773450087567477370975476939 : Int) * 1408007905984600609846630285312 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))) = N3.frac (-76773450087567477370975476939) (1100006176550469226442679910400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (8800049412403753811541439283200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-614187609158679863010251590293 : Int) * (1 : Int) = (0 : Int) * 1 * 8800049412403753811541439283200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (1100006176550469226442679910400 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-76773450087567477370975476939 : Int) * (1 : Int) = (0 : Int) * 1 * 1100006176550469226442679910400 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (14864948331763097654630809600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (14864948331763097654630809600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-85587927892514548171668986387 : Int) * 1 + (0 : Int) * 14864948331763097654630809600000000000000) * (14864948331763097654630809600000000000000 : Int) = (-85587927892514548171668986387 : Int) * 14864948331763097654630809600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) = N3.frac (-85587927892514548171668986387) (14864948331763097654630809600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (550003088275234613221339955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (550003088275234613221339955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-3166753329400114310342174547341 : Int) * 1 + (0 : Int) * 550003088275234613221339955200000000000000) * (550003088275234613221339955200000000000000 : Int) = (-3166753329400114310342174547341 : Int) * 550003088275234613221339955200000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) = N3.frac (-3166753329400114310342174547341) (550003088275234613221339955200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (3520019764961501524616575713280 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-9564696336226092804322314378327 : Int) * 35200197649615015246165757132800 - (-7462598544002538025927961105757 : Int) * 35200197649615015246165757132800) * (3520019764961501524616575713280 : Int) = (-210209779222355477839435327257 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))) = N3.frac (-210209779222355477839435327257) (3520019764961501524616575713280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (190271338646567649979274362880 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-51701061105653140265963493669 : Int) * 35200197649615015246165757132800 - (-7462598544298108416844569155319 : Int) * 190271338646567649979274362880) * (17600098824807507623082878566400 : Int) = (-1051048880123861266179338586723 : Int) * 190271338646567649979274362880 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))) = N3.frac (-1051048880123861266179338586723) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (3520019764961501524616575713280 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (17600098824807507623082878566400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-210209779222355477839435327257 : Int) * (17600098824807507623082878566400000000000 : Int) = (-301868688103193037156291421114994346007 : Int) * 15000000000 * 3520019764961501524616575713280 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)))) = N3.frac (-301868688103193037156291421114994346007) (17600098824807507623082878566400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (88000494124037538115414392832000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-1051048880123861266179338586723 : Int) * (88000494124037538115414392832000000000000 : Int) = (-1509343417556751378443901994955179692973 : Int) * 15000000000 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)))) = N3.frac (-1509343417556751378443901994955179692973) (88000494124037538115414392832000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (14864948331763097654630809600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (17600098824807507623082878566400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (2200012353100938452885359820800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-85587927892514548171668986387 : Int) * 17600098824807507623082878566400000000000 + (-301868688103193037156291421114994346007 : Int) * 14864948331763097654630809600000000000000) * (2200012353100938452885359820800000000000000 : Int) = (-37733586025566142972628580768781303236151 : Int) * 14864948331763097654630809600000000000000 * 17600098824807507623082878566400000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) = N3.frac (-37733586025566142972628580768781303236151) (2200012353100938452885359820800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (550003088275234613221339955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (88000494124037538115414392832000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (2200012353100938452885359820800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-3166753329400114310342174547341 : Int) * 88000494124037538115414392832000000000000 + (-1509343417556751378443901994955179692973 : Int) * 550003088275234613221339955200000000000000) * (2200012353100938452885359820800000000000000 : Int) = (-37733585451585797778698007115248190513689 : Int) * 550003088275234613221339955200000000000000 * 88000494124037538115414392832000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) = N3.frac (-37733585451585797778698007115248190513689) (2200012353100938452885359820800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-7462598544298108416844569155319 : Int) * 35200197649615015246165757132800 - (-5805945034214388570315668657193 : Int) * 35200197649615015246165757132800) * (17600098824807507623082878566400 : Int) = (-828326755041859923264450249063 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))) = N3.frac (-828326755041859923264450249063) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-7462598544002538025927961105757 : Int) * 7040039529923003049233151426560 - (-1161189006866055122630956341351 : Int) * 35200197649615015246165757132800) * (17600098824807507623082878566400 : Int) = (-828326754836131206386589699501 : Int) * 35200197649615015246165757132800 * 7040039529923003049233151426560 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))) = N3.frac (-828326754836131206386589699501) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (2200012353100938452885359820800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-828326755041859923264450249063 : Int) * (2200012353100938452885359820800000000000000 : Int) = (-57137740598525826562265228978025237732109 : Int) * 375000000000 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)))) = N3.frac (-57137740598525826562265228978025237732109) (2200012353100938452885359820800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (2200012353100938452885359820800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-828326754836131206386589699501 : Int) * (2200012353100938452885359820800000000000000 : Int) = (-57137740584334719022776516602187707723343 : Int) * 375000000000 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)))) = N3.frac (-57137740584334719022776516602187707723343) (2200012353100938452885359820800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (2200012353100938452885359820800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (2200012353100938452885359820800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (110000617655046922644267991040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-37733586025566142972628580768781303236151 : Int) * 2200012353100938452885359820800000000000000 + (-57137740598525826562265228978025237732109 : Int) * 2200012353100938452885359820800000000000000) * (110000617655046922644267991040000000000000 : Int) = (-4743566331204598476744690487340327048413 : Int) * 2200012353100938452885359820800000000000000 * 2200012353100938452885359820800000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) = N3.frac (-4743566331204598476744690487340327048413) (110000617655046922644267991040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (2200012353100938452885359820800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (2200012353100938452885359820800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (275001544137617306610669977600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-37733585451585797778698007115248190513689 : Int) * 2200012353100938452885359820800000000000000 + (-57137740584334719022776516602187707723343 : Int) * 2200012353100938452885359820800000000000000) * (275001544137617306610669977600000000000000 : Int) = (-11858915754490064600184315464679487279629 : Int) * 2200012353100938452885359820800000000000000 * 2200012353100938452885359820800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) = N3.frac (-11858915754490064600184315464679487279629) (275001544137617306610669977600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-1161189006866055122630956341351 : Int) * 35200197649615015246165757132800 - (-4664355254162133311635108465389 : Int) * 7040039529923003049233151426560) * (17600098824807507623082878566400 : Int) = (-570794890084071150759836620683 : Int) * 7040039529923003049233151426560 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))) = N3.frac (-570794890084071150759836620683) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-5805945034214388570315668657193 : Int) * 35200197649615015246165757132800 - (-4664355254258055538021166514951 : Int) * 35200197649615015246165757132800) * (17600098824807507623082878566400 : Int) = (-570794889978166516147251071121 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))) = N3.frac (-570794889978166516147251071121) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (44000247062018769057707196416000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-570794890084071150759836620683 : Int) * (44000247062018769057707196416000000000000 : Int) = (-992628265099933057262377967508659733557 : Int) * 7500000000 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)))) = N3.frac (-992628265099933057262377967508659733557) (44000247062018769057707196416000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (44000247062018769057707196416000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-570794889978166516147251071121 : Int) * (44000247062018769057707196416000000000000 : Int) = (-992628264915761938095474358375435523759 : Int) * 7500000000 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)))) = N3.frac (-992628264915761938095474358375435523759) (44000247062018769057707196416000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (110000617655046922644267991040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (44000247062018769057707196416000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (220001235310093845288535982080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-4743566331204598476744690487340327048413 : Int) * 44000247062018769057707196416000000000000 + (-992628265099933057262377967508659733557 : Int) * 110000617655046922644267991040000000000000) * (220001235310093845288535982080000000000000 : Int) = (-14450273987908862239801270812223952764611 : Int) * 110000617655046922644267991040000000000000 * 44000247062018769057707196416000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))))) = N3.frac (-14450273987908862239801270812223952764611) (220001235310093845288535982080000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (275001544137617306610669977600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (44000247062018769057707196416000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-11858915754490064600184315464679487279629 : Int) * 44000247062018769057707196416000000000000 + (-992628264915761938095474358375435523759 : Int) * 275001544137617306610669977600000000000000) * (1100006176550469226442679910400000000000000 : Int) = (-72251369640854306853124120818103837212491 : Int) * 275001544137617306610669977600000000000000 * 44000247062018769057707196416000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))))) = N3.frac (-72251369640854306853124120818103837212491) (1100006176550469226442679910400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-4664355254258055538021166514951 : Int) * 17600098824807507623082878566400 - (-2036654396567653637008328642523 : Int) * 35200197649615015246165757132800) * (7040039529923003049233151426560 : Int) = (-118209292224549652800901845981 : Int) * 35200197649615015246165757132800 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo))) = N3.frac (-118209292224549652800901845981) (7040039529923003049233151426560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (88000494124037538115414392832 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-4664355254162133311635108465389 : Int) * 35200197649615015246165757132800 - (-4073308793299155430048799359389 : Int) * 35200197649615015246165757132800) * (88000494124037538115414392832 : Int) = (-1477616152157444703965772765 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi))) = N3.frac (-1477616152157444703965772765) (88000494124037538115414392832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (220001235310093845288535982080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-118209292224549652800901845981 : Int) * (220001235310093845288535982080000000000000 : Int) = (-3168588317475973120291400037396348965637 : Int) * 93750000000 * 7040039529923003049233151426560 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)))) = N3.frac (-3168588317475973120291400037396348965637) (220001235310093845288535982080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (88000494124037538115414392832 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (550003088275234613221339955200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-1477616152157444703965772765 : Int) * (550003088275234613221339955200000000000 : Int) = (-7921470790208373172602951262482906881 : Int) * 93750000000 * 88000494124037538115414392832 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)))) = N3.frac (-7921470790208373172602951262482906881) (550003088275234613221339955200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (220001235310093845288535982080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (220001235310093845288535982080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (27500154413761730661066997760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-14450273987908862239801270812223952764611 : Int) * 220001235310093845288535982080000000000000 + (-3168588317475973120291400037396348965637 : Int) * 220001235310093845288535982080000000000000) * (27500154413761730661066997760000000000000 : Int) = (-2202357788173104420011583856202537716281 : Int) * 220001235310093845288535982080000000000000 * 220001235310093845288535982080000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo))))) = N3.frac (-2202357788173104420011583856202537716281) (27500154413761730661066997760000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (550003088275234613221339955200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-72251369640854306853124120818103837212491 : Int) * 550003088275234613221339955200000000000 + (-7921470790208373172602951262482906881 : Int) * 1100006176550469226442679910400000000000000) * (1100006176550469226442679910400000000000000 : Int) = (-88094311221271053198330023343069650974491 : Int) * 1100006176550469226442679910400000000000000 * 550003088275234613221339955200000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi))))) = N3.frac (-88094311221271053198330023343069650974491) (1100006176550469226442679910400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (1100006176550469226442679910400 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-4073308793299155430048799359389 : Int) * 35200197649615015246165757132800 - (-4028125730886925925137776834621 : Int) * 35200197649615015246165757132800) * (1100006176550469226442679910400 : Int) = (-1411970700382172028469453899 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo))) = N3.frac (-1411970700382172028469453899) (1100006176550469226442679910400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-2036654396567653637008328642523 : Int) * 35200197649615015246165757132800 - (-4028125731621722278021594884183 : Int) * 17600098824807507623082878566400) * (35200197649615015246165757132800 : Int) = (-45183061513584995995062400863 : Int) * 17600098824807507623082878566400 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi))) = N3.frac (-45183061513584995995062400863) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (1100006176550469226442679910400 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (34375193017202163326333747200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-1411970700382172028469453899 : Int) * (34375193017202163326333747200000000000000 : Int) = (-44124084386472218989543043667593515367 : Int) * 93750000000 * 1100006176550469226442679910400 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)))) = N3.frac (-44124084386472218989543043667593515367) (34375193017202163326333747200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-45183061513584995995062400863 : Int) * (1100006176550469226442679910400000000000000 : Int) = (-1411970672284470104341171694970395866379 : Int) * 93750000000 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)))) = N3.frac (-1411970672284470104341171694970395866379) (1100006176550469226442679910400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (27500154413761730661066997760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (34375193017202163326333747200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (137500772068808653305334988800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-2202357788173104420011583856202537716281 : Int) * 34375193017202163326333747200000000000000 + (-44124084386472218989543043667593515367 : Int) * 27500154413761730661066997760000000000000) * (137500772068808653305334988800000000000000 : Int) = (-11188285278411410976016091455683062642873 : Int) * 27500154413761730661066997760000000000000 * 34375193017202163326333747200000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo))))) = N3.frac (-11188285278411410976016091455683062642873) (137500772068808653305334988800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (110000617655046922644267991040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-88094311221271053198330023343069650974491 : Int) * 1100006176550469226442679910400000000000000 + (-1411970672284470104341171694970395866379 : Int) * 1100006176550469226442679910400000000000000) * (110000617655046922644267991040000000000000 : Int) = (-8950628189355552330267119503804004684087 : Int) * 1100006176550469226442679910400000000000000 * 1100006176550469226442679910400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi))))) = N3.frac (-8950628189355552330267119503804004684087) (110000617655046922644267991040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (8800049412403753811541439283200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-4028125731621722278021594884183 : Int) * 35200197649615015246165757132800 - (-4487206854958564205840717377371 : Int) * 35200197649615015246165757132800) * (8800049412403753811541439283200 : Int) = (114770280834210481954780623297 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))) = N3.frac (114770280834210481954780623297) (8800049412403753811541439283200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-4028125730886925925137776834621 : Int) * 17600098824807507623082878566400 - (-2243603433191284420697939725857 : Int) * 35200197649615015246165757132800) * (35200197649615015246165757132800 : Int) = (459081135495642916258102617093 : Int) * 35200197649615015246165757132800 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))) = N3.frac (459081135495642916258102617093) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (8800049412403753811541439283200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (275001544137617306610669977600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (114770280834210481954780623297 : Int) * (275001544137617306610669977600000000000000 : Int) = (3586571276030820800808824317379656458901 : Int) * 93750000000 * 8800049412403753811541439283200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo)))) = N3.frac (3586571276030820800808824317379656458901) (275001544137617306610669977600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (459081135495642916258102617093 : Int) * (1100006176550469226442679910400000000000000 : Int) = (14346285484085814087900492478736882460969 : Int) * 93750000000 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi)))) = N3.frac (14346285484085814087900492478736882460969) (1100006176550469226442679910400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (137500772068808653305334988800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (275001544137617306610669977600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (55000308827523461322133995520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-11188285278411410976016091455683062642873 : Int) * 275001544137617306610669977600000000000000 + (3586571276030820800808824317379656458901 : Int) * 137500772068808653305334988800000000000000) * (55000308827523461322133995520000000000000 : Int) = (-3757999856158400230244671718797293765369 : Int) * 137500772068808653305334988800000000000000 * 275001544137617306610669977600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))))) = N3.frac (-3757999856158400230244671718797293765369) (55000308827523461322133995520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (110000617655046922644267991040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-8950628189355552330267119503804004684087 : Int) * 1100006176550469226442679910400000000000000 + (14346285484085814087900492478736882460969 : Int) * 110000617655046922644267991040000000000000) * (1100006176550469226442679910400000000000000 : Int) = (-75159996409469709214770702559303164379901 : Int) * 110000617655046922644267991040000000000000 * 1100006176550469226442679910400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))))) = N3.frac (-75159996409469709214770702559303164379901) (1100006176550469226442679910400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-51903680340239708293182857698881 : Int) * 35200197649615015246165757132800 - (-32348732286936498285474925080567 : Int) * 35200197649615015246165757132800) * (17600098824807507623082878566400 : Int) = (-9777474026651605003853966309157 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo))) = N3.frac (-9777474026651605003853966309157) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (3520019764961501524616575713280 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-51903680340183715699702909649319 : Int) * 35200197649615015246165757132800 - (-32348732287331892758656808130129 : Int) * 35200197649615015246165757132800) * (3520019764961501524616575713280 : Int) = (-1955494805285182294104610151919 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi))) = N3.frac (-1955494805285182294104610151919) (3520019764961501524616575713280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-9777474026651605003853966309157 : Int) * (1100006176550469226442679910400000000000000 : Int) = (-475540944778351573604482822602186448507729 : Int) * 187500000000 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)))) = N3.frac (-475540944778351573604482822602186448507729) (1100006176550469226442679910400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (3520019764961501524616575713280 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (220001235310093845288535982080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-1955494805285182294104610151919 : Int) * (220001235310093845288535982080000000000000 : Int) = (-95108188953474931418869977312839089942643 : Int) * 187500000000 * 3520019764961501524616575713280 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)))) = N3.frac (-95108188953474931418869977312839089942643) (220001235310093845288535982080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 1100006176550469226442679910400000000000000 + (-475540944778351573604482822602186448507729 : Int) * 1) * (1100006176550469226442679910400000000000000 : Int) = (-475540944778351573604482822602186448507729 : Int) * 1 * 1100006176550469226442679910400000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo))))) = N3.frac (-475540944778351573604482822602186448507729) (1100006176550469226442679910400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (220001235310093845288535982080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (220001235310093845288535982080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 220001235310093845288535982080000000000000 + (-95108188953474931418869977312839089942643 : Int) * 1) * (220001235310093845288535982080000000000000 : Int) = (-95108188953474931418869977312839089942643 : Int) * 1 * 220001235310093845288535982080000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi))))) = N3.frac (-95108188953474931418869977312839089942643) (220001235310093845288535982080000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-33197897572174390367178617486961 : Int) * 35200197649615015246165757132800 - (-51903680340183715699702909649319 : Int) * 17600098824807507623082878566400) * (35200197649615015246165757132800 : Int) = (-14492114804165065034654325324603 : Int) * 17600098824807507623082878566400 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo))) = N3.frac (-14492114804165065034654325324603) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (880004941240375381154143928320 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-1659894878603326740231321173109 : Int) * 35200197649615015246165757132800 - (-51903680340239708293182857698881 : Int) * 880004941240375381154143928320) * (35200197649615015246165757132800 : Int) = (-14492114803893361316069989225479 : Int) * 880004941240375381154143928320 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi))) = N3.frac (-14492114803893361316069989225479) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (3520019764961501524616575713280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-14492114804165065034654325324603 : Int) * (3520019764961501524616575713280000000000000 : Int) = (-314999967706215102681997473958535755131781 : Int) * 300000000000 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)))) = N3.frac (-314999967706215102681997473958535755131781) (3520019764961501524616575713280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (3520019764961501524616575713280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-14492114803893361316069989225479 : Int) * (3520019764961501524616575713280000000000000 : Int) = (-314999967700309362647759914914377127765433 : Int) * 300000000000 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)))) = N3.frac (-314999967700309362647759914914377127765433) (3520019764961501524616575713280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (3520019764961501524616575713280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (17600098824807507623082878566400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-475540944778351573604482822602186448507729 : Int) * 3520019764961501524616575713280000000000000 + (-314999967706215102681997473958535755131781 : Int) * 1100006176550469226442679910400000000000000) * (17600098824807507623082878566400000000000000 : Int) = (-9183654954984700691081712531427661951782569 : Int) * 1100006176550469226442679910400000000000000 * 3520019764961501524616575713280000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo))))) = N3.frac (-9183654954984700691081712531427661951782569) (17600098824807507623082878566400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (220001235310093845288535982080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (3520019764961501524616575713280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (3520019764961501524616575713280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-95108188953474931418869977312839089942643 : Int) * 3520019764961501524616575713280000000000000 + (-314999967700309362647759914914377127765433 : Int) * 220001235310093845288535982080000000000000) * (3520019764961501524616575713280000000000000 : Int) = (-1836730990955908265349679551919802566847721 : Int) * 220001235310093845288535982080000000000000 * 3520019764961501524616575713280000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi))))) = N3.frac (-1836730990955908265349679551919802566847721) (3520019764961501524616575713280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (880004941240375381154143928320 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-77579001959955051845070868990509 : Int) * 880004941240375381154143928320 - (-1659894878603326740231321173109 : Int) * 35200197649615015246165757132800) * (35200197649615015246165757132800 : Int) = (-11183206815821982235818022066149 : Int) * 35200197649615015246165757132800 * 880004941240375381154143928320 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo))) = N3.frac (-11183206815821982235818022066149) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (1408007905984600609846630285312 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-77579001959839164802231755940947 : Int) * 17600098824807507623082878566400 - (-33197897572174390367178617486961 : Int) * 35200197649615015246165757132800) * (1408007905984600609846630285312 : Int) = (-447328272619615362714980838681 : Int) * 35200197649615015246165757132800 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi))) = N3.frac (-447328272619615362714980838681) (1408007905984600609846630285312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (17600098824807507623082878566400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-11183206815821982235818022066149 : Int) * (17600098824807507623082878566400000000000000 : Int) = (-24929365190189229235623883690188892483761 : Int) * 500000000000 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)))) = N3.frac (-24929365190189229235623883690188892483761) (17600098824807507623082878566400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (1408007905984600609846630285312 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (704003952992300304923315142656000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-447328272619615362714980838681 : Int) * (704003952992300304923315142656000000000000 : Int) = (-997174607578001507979704195132948201109 : Int) * 500000000000 * 1408007905984600609846630285312 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)))) = N3.frac (-997174607578001507979704195132948201109) (704003952992300304923315142656000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (17600098824807507623082878566400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (17600098824807507623082878566400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (1760009882480750762308287856640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-9183654954984700691081712531427661951782569 : Int) * 17600098824807507623082878566400000000000000 + (-24929365190189229235623883690188892483761 : Int) * 17600098824807507623082878566400000000000000) * (1760009882480750762308287856640000000000000 : Int) = (-920858432017488992031733641511785084426633 : Int) * 17600098824807507623082878566400000000000000 * 17600098824807507623082878566400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo))))) = N3.frac (-920858432017488992031733641511785084426633) (1760009882480750762308287856640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (3520019764961501524616575713280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (704003952992300304923315142656000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (1760009882480750762308287856640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-1836730990955908265349679551919802566847721 : Int) * 704003952992300304923315142656000000000000 + (-997174607578001507979704195132948201109 : Int) * 3520019764961501524616575713280000000000000) * (1760009882480750762308287856640000000000000 : Int) = (-920858431996899136444789036447733653926633 : Int) * 3520019764961501524616575713280000000000000 * 704003952992300304923315142656000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi))))) = N3.frac (-920858431996899136444789036447733653926633) (1760009882480750762308287856640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-86603795643277740887188052975253 : Int) * 35200197649615015246165757132800 - (-77579001959839164802231755940947 : Int) * 35200197649615015246165757132800) * (17600098824807507623082878566400 : Int) = (-4512396841719288042478148517153 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo))) = N3.frac (-4512396841719288042478148517153) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-86603795643221748293708104925691 : Int) * 35200197649615015246165757132800 - (-77579001959955051845070868990509 : Int) * 35200197649615015246165757132800) * (17600098824807507623082878566400 : Int) = (-4512396841633348224318617967591 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi))) = N3.frac (-4512396841633348224318617967591) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-4512396841719288042478148517153 : Int) * (1 : Int) = (0 : Int) * 1 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-4512396841633348224318617967591 : Int) * (1 : Int) = (0 : Int) * 1 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (1760009882480750762308287856640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (1760009882480750762308287856640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-920858432017488992031733641511785084426633 : Int) * 1 + (0 : Int) * 1760009882480750762308287856640000000000000) * (1760009882480750762308287856640000000000000 : Int) = (-920858432017488992031733641511785084426633 : Int) * 1760009882480750762308287856640000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo))))) = N3.frac (-920858432017488992031733641511785084426633) (1760009882480750762308287856640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (1760009882480750762308287856640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (1760009882480750762308287856640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-920858431996899136444789036447733653926633 : Int) * 1 + (0 : Int) * 1760009882480750762308287856640000000000000) * (1760009882480750762308287856640000000000000 : Int) = (-920858431996899136444789036447733653926633 : Int) * 1760009882480750762308287856640000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi))))) = N3.frac (-920858431996899136444789036447733653926633) (1760009882480750762308287856640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-14735806737905142036495031780077 : Int) * 35200197649615015246165757132800 - (-4487206854958564205840717377371 : Int) * 35200197649615015246165757132800) * (17600098824807507623082878566400 : Int) = (-5124299941473288915327157201353 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))) = N3.frac (-5124299941473288915327157201353) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (7040039529923003049233151426560 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-2947161347561843962021794746103 : Int) * 17600098824807507623082878566400 - (-2243603433191284420697939725857 : Int) * 7040039529923003049233151426560) * (35200197649615015246165757132800 : Int) = (-10248599871426650968713094278801 : Int) * 7040039529923003049233151426560 * 17600098824807507623082878566400 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))) = N3.frac (-10248599871426650968713094278801) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (4400024706201876905770719641600 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-20586652159880350528408235106819 : Int) * 35200197649615015246165757132800 - (-13693024109116001585813690484987 : Int) * 35200197649615015246165757132800) * (4400024706201876905770719641600 : Int) = (-861703506345543617824318077729 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.lo))) = N3.frac (-861703506345543617824318077729) (4400024706201876905770719641600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (8800049412403753811541439283200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-20586652159824357934928287057257 : Int) * 35200197649615015246165757132800 - (-13693024109331712710918078534549 : Int) * 35200197649615015246165757132800) * (8800049412403753811541439283200 : Int) = (-1723407012623161306002552130677 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.hi))) = N3.frac (-1723407012623161306002552130677) (8800049412403753811541439283200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (4400024706201876905770719641600 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-5124299941473288915327157201353 : Int) * 4400024706201876905770719641600 + (-861703506345543617824318077729 : Int) * 17600098824807507623082878566400) * (17600098824807507623082878566400 : Int) = (-8571113966855463386624429512269 : Int) * 17600098824807507623082878566400 * 4400024706201876905770719641600 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.lo)))) = N3.frac (-8571113966855463386624429512269) (17600098824807507623082878566400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (8800049412403753811541439283200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-10248599871426650968713094278801 : Int) * 8800049412403753811541439283200 + (-1723407012623161306002552130677 : Int) * 35200197649615015246165757132800) * (35200197649615015246165757132800 : Int) = (-17142227921919296192723302801509 : Int) * 35200197649615015246165757132800 * 8800049412403753811541439283200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.hi)))) = N3.frac (-17142227921919296192723302801509) (35200197649615015246165757132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (209809527692884297646080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-199648164530550000 : Int) * (157148464642155793327314923 : Int) * (209809527692884297646080000000000000000 : Int) = (-627488050492008781113152631531166087953 : Int) * 160071966318423689 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G012082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-627488050492008781113152631531166087953) (209809527692884297646080000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (1678476221543074381168640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-199648164530550000 : Int) * (1257187716482548928405104471 : Int) * (1678476221543074381168640000000000000000 : Int) = (-5019904401321887491521257796573388421781 : Int) * 160071966318423689 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G012082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-5019904401321887491521257796573388421781) (1678476221543074381168640000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (4400024706201876905770719641600 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-32348732287331892758656808130129 : Int) * 35200197649615015246165757132800 - (-20586652159824357934928287057257 : Int) * 35200197649615015246165757132800) * (4400024706201876905770719641600 : Int) = (-1470260015938441852966065134109 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo))) = N3.frac (-1470260015938441852966065134109) (4400024706201876905770719641600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (8800049412403753811541439283200 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-32348732286936498285474925080567 : Int) * 35200197649615015246165757132800 - (-20586652159880350528408235106819 : Int) * 35200197649615015246165757132800) * (8800049412403753811541439283200 : Int) = (-2940520031764036939266672493437 : Int) * 35200197649615015246165757132800 * 35200197649615015246165757132800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi))) = N3.frac (-2940520031764036939266672493437) (8800049412403753811541439283200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (209809527692884297646080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (4400024706201876905770719641600 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (26855619544689190098698240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-627488050492008781113152631531166087953 : Int) * 4400024706201876905770719641600 + (-1470260015938441852966065134109 : Int) * 209809527692884297646080000000000000000) * (26855619544689190098698240000000000000000 : Int) = (-89292225443070152870215867976791261211109 : Int) * 209809527692884297646080000000000000000 * 4400024706201876905770719641600 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)))) = N3.frac (-89292225443070152870215867976791261211109) (26855619544689190098698240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (1678476221543074381168640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (8800049412403753811541439283200 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (53711239089378380197396480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-5019904401321887491521257796573388421781 : Int) * 8800049412403753811541439283200 + (-2940520031764036939266672493437 : Int) * 1678476221543074381168640000000000000000) * (53711239089378380197396480000000000000000 : Int) = (-178584450801797695500571561095798868950117 : Int) * 1678476221543074381168640000000000000000 * 8800049412403753811541439283200 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)))) = N3.frac (-178584450801797695500571561095798868950117) (53711239089378380197396480000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (26855619544689190098698240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (26855619544689190098698240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-89292225443070152870215867976791261211109 : Int) * 1 + (0 : Int) * 26855619544689190098698240000000000000000) * (26855619544689190098698240000000000000000 : Int) = (-89292225443070152870215867976791261211109 : Int) * 26855619544689190098698240000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)))) + (0 : Rat)) = N3.frac (-89292225443070152870215867976791261211109) (26855619544689190098698240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (53711239089378380197396480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (53711239089378380197396480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-178584450801797695500571561095798868950117 : Int) * 1 + (0 : Int) * 53711239089378380197396480000000000000000) * (53711239089378380197396480000000000000000 : Int) = (-178584450801797695500571561095798868950117 : Int) * 53711239089378380197396480000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)))) + (0 : Rat)) = N3.frac (-178584450801797695500571561095798868950117) (53711239089378380197396480000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (17600098824807507623082878566400 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (53711239089378380197396480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (107422478178756760394792960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-8571113966855463386624429512269 : Int) * 53711239089378380197396480000000000000000 - (-178584450801797695500571561095798868950117 : Int) * 17600098824807507623082878566400) * (107422478178756760394792960000000000000000 : Int) = (304854973583237338104265500656752767197109 : Int) * 17600098824807507623082878566400 * 53711239089378380197396480000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.lo)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)))) + (0 : Rat))) = N3.frac (304854973583237338104265500656752767197109) (107422478178756760394792960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (35200197649615015246165757132800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (26855619544689190098698240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (214844956357513520789585920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-17142227921919296192723302801509 : Int) * 26855619544689190098698240000000000000000 - (-89292225443070152870215867976791261211109 : Int) * 35200197649615015246165757132800) * (214844956357513520789585920000000000000000 : Int) = (609709947575815518660437253863713634610747 : Int) * 35200197649615015246165757132800 * 26855619544689190098698240000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.hi)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)))) + (0 : Rat))) = N3.frac (609709947575815518660437253863713634610747) (214844956357513520789585920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (55000308827523461322133995520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (27500154413761730661066997760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-3757999856158400230244671718797293765369 : Int) * (27500154413761730661066997760000000000000 : Int) = (-3757999856158400230244671718797293765369 : Int) * 1 * 55000308827523461322133995520000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo)))))) = N3.frac (-3757999856158400230244671718797293765369) (27500154413761730661066997760000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (1100006176550469226442679910400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (550003088275234613221339955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-75159996409469709214770702559303164379901 : Int) * (550003088275234613221339955200000000000000 : Int) = (-75159996409469709214770702559303164379901 : Int) * 1 * 1100006176550469226442679910400000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi)))))) = N3.frac (-75159996409469709214770702559303164379901) (550003088275234613221339955200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (107422478178756760394792960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (550003088275234613221339955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (13750077206880865330533498880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((304854973583237338104265500656752767197109 : Int) * 550003088275234613221339955200000000000000 - (-75159996409469709214770702559303164379901 : Int) * 107422478178756760394792960000000000000000) * (13750077206880865330533498880000000000000000 : Int) = (40900436528891122007715251648046933310727477 : Int) * 107422478178756760394792960000000000000000 * 550003088275234613221339955200000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.lo)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))))))) = N3.frac (40900436528891122007715251648046933310727477) (13750077206880865330533498880000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (214844956357513520789585920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (27500154413761730661066997760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (3437519301720216332633374720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((609709947575815518660437253863713634610747 : Int) * 27500154413761730661066997760000000000000 - (-3757999856158400230244671718797293765369 : Int) * 214844956357513520789585920000000000000000) * (3437519301720216332633374720000000000000000 : Int) = (10225109143232848327347580026669079874443077 : Int) * 214844956357513520789585920000000000000000 * 27500154413761730661066997760000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.hi)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))))))) = N3.frac (10225109143232848327347580026669079874443077) (3437519301720216332633374720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (13750077206880865330533498880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (1760009882480750762308287856640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((40900436528891122007715251648046933310727477 : Int) * 1760009882480750762308287856640000000000000 - (-920858431996899136444789036447733653926633 : Int) * 13750077206880865330533498880000000000000000) * (220001235310093845288535982080000000000000000 : Int) = (769514288461870344179042655924717639712468757 : Int) * 13750077206880865330533498880000000000000000 * 1760009882480750762308287856640000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.lo)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)))))) = N3.frac (769514288461870344179042655924717639712468757) (220001235310093845288535982080000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (3437519301720216332633374720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (1760009882480750762308287856640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((10225109143232848327347580026669079874443077 : Int) * 1760009882480750762308287856640000000000000 - (-920858432017488992031733641511785084426633 : Int) * 3437519301720216332633374720000000000000000) * (220001235310093845288535982080000000000000000 : Int) = (769514289169088416954211826895794247517686053 : Int) * 3437519301720216332633374720000000000000000 * 1760009882480750762308287856640000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.hi)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)))))) = N3.frac (769514289169088416954211826895794247517686053) (220001235310093845288535982080000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (237083325769 : Int) * (549755813888 : Int) = (237083325769 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G012082FS48.d.lo) = N3.frac (237083325769) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (118541663331 : Int) * (274877906944 : Int) = (118541663331 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G012082FS48.d.hi) = N3.frac (118541663331) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((769514288461870344179042655924717639712468757 : Int) * 274877906944 - (118541663331 : Int) * 220001235310093845288535982080000000000000000) * (220001235310093845288535982080000000000000000 : Int) = (674638302761621581758777415629717639712468757 : Int) * 220001235310093845288535982080000000000000000 * 274877906944 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.lo)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G012082FS48.d.hi)) = N3.frac (674638302761621581758777415629717639712468757) (220001235310093845288535982080000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((769514289169088416954211826895794247517686053 : Int) * 549755813888 - (237083325769 : Int) * 220001235310093845288535982080000000000000000) * (220001235310093845288535982080000000000000000 : Int) = (674638303826200319339827472293294247517686053 : Int) * 220001235310093845288535982080000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.hi)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G012082FS48.d.lo)) = N3.frac (674638303826200319339827472293294247517686053) (220001235310093845288535982080000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G012082D.lo = N3.frac (674638302761621581758777415629717639712468757) (220001235310093845288535982080000000000000000) := by simp only [q11EdgeS005G012082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G012082D.hi = N3.frac (674638303826200319339827472293294247517686053) (220001235310093845288535982080000000000000000) := by simp only [q11EdgeS005G012082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (674638302761621581758777415629717639712468757 : Int) * 220001235310093845288535982080000000000000000 = (674638302761621581758777415629717639712468757 : Int) * 220001235310093845288535982080000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.lo)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G012082FS48.d.hi)) = q11EdgeS005G012082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (220001235310093845288535982080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (674638303826200319339827472293294247517686053 : Int) * 220001235310093845288535982080000000000000000 = (674638303826200319339827472293294247517686053 : Int) * 220001235310093845288535982080000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E2.l.hi) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E2.a.hi)))) - (((q11EdgeS005G012082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * q11EdgeS005G012082E0.l.lo) + (q11EdgeS005G012082Yp * q11EdgeS005G012082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 0 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 5 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 6 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 7 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082PE.getD 8 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 0 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 1 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 2 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 4 dflt).l.hi) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G012082Xp * (q11EdgeS005G012082FE.getD 3 dflt).l.lo) + (q11EdgeS005G012082Yp * (q11EdgeS005G012082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G012082FS48.d.lo)) = q11EdgeS005G012082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G012082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G012082C q11LiteralS005G012082S = q11EdgeS005G012082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G012082C q11LiteralS005G012082S q11EdgeS005G012082X q11EdgeS005G012082Y q11EdgeS005G012082PE q11EdgeS005G012082FE q11EdgeS005G012082E0 q11EdgeS005G012082E2 q11LiteralS005G012082FS48 q11EdgeS005G012082W
    q11EdgeS005G012082X_exact q11EdgeS005G012082Y_exact q11EdgeS005G012082PE_exact q11EdgeS005G012082FE_exact q11EdgeS005G012082E0_exact q11EdgeS005G012082E2_exact q11LiteralS005G012082FS48_exact q11EdgeS005G012082WCore_exact
theorem q11EdgeS005G012082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G012082C q11LiteralS005G012082S = (q11EdgeS005G012082W, q11EdgeS005G012082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G012082C q11LiteralS005G012082S q11EdgeS005G012082X q11EdgeS005G012082Y q11EdgeS005G012082Xp q11EdgeS005G012082Yp q11EdgeS005G012082PE q11EdgeS005G012082FE q11EdgeS005G012082E0 q11EdgeS005G012082E2 q11LiteralS005G012082FS48 q11EdgeS005G012082W q11EdgeS005G012082D
    q11EdgeS005G012082X_exact q11EdgeS005G012082Y_exact q11EdgeS005G012082Xp_exact q11EdgeS005G012082Yp_exact q11EdgeS005G012082PE_exact q11EdgeS005G012082FE_exact q11EdgeS005G012082E0_exact q11EdgeS005G012082E2_exact q11LiteralS005G012082FS48_exact q11EdgeS005G012082WCore_exact q11EdgeS005G012082DCore_exact
def q11EdgeS005G012082TAtanMagnitude : Rat := ((312365117 : Rat) / 250000000)
def q11EdgeS005G012082TAtanReduced : Rat := ((250000000 : Rat) / 312365117)
def q11EdgeS005G012082TAtanRatio : Rat := ((62904649 : Rat) / 1999460468)
def q11EdgeS005G012082TAtanDown : Rat := ((17295764063 : Rat) / 549755813888)
def q11EdgeS005G012082TAtanUp : Rat := ((34591528127 : Rat) / 1099511627776)
def q11EdgeS005G012082TAtanIndex : Nat := 3
theorem q11EdgeS005G012082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G012082T = q11EdgeS005G012082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G012082T = N3.frac (312365117) (250000000) := by simp only [q11LiteralS005G012082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 250000000 ≤ (312365117 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G012082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082TAtanMagnitude = N3.frac (312365117) (250000000) := by simp only [q11EdgeS005G012082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (312365117 : Int) * 250000000 = (312365117 : Int) * 250000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G012082T = q11EdgeS005G012082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G012082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082TAtanMagnitude = q11EdgeS005G012082TAtanReduced := by
  have hBridge1 : q11EdgeS005G012082TAtanMagnitude = N3.frac (312365117) (250000000) := by simp only [q11EdgeS005G012082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G012082TAtanReduced = N3.frac (250000000) (312365117) := by simp only [q11EdgeS005G012082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (250000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 250000000 < (312365117 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G012082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 250000000 * (312365117 : Int) = (250000000 : Int) * 1 * (312365117 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G012082TAtanMagnitude) = N3.frac (250000000) (312365117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G012082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G012082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G012082TAtanMagnitude) = N3.frac (250000000) (312365117) := hBridge14.trans hBridge13
  have hInt16 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (250000000 : Int) * 312365117 = (250000000 : Int) * 312365117 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G012082TAtanMagnitude) = q11EdgeS005G012082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G012082TAtanIndex_exact : atIdx q11EdgeS005G012082TAtanReduced = q11EdgeS005G012082TAtanIndex := by
  have hBridge1 : q11EdgeS005G012082TAtanReduced = N3.frac (250000000) (312365117) := by simp only [q11EdgeS005G012082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (312365117 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 312365117 ≤ (250000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (312365117 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 312365117 ≤ (250000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (312365117 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 312365117 ≤ (250000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G012082TAtanIndex]
theorem q11EdgeS005G012082TAtanRatio_exact : (q11EdgeS005G012082TAtanReduced - (q11EdgeS005G012082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082TAtanReduced * ((q11EdgeS005G012082TAtanIndex : Rat) / 4)) = q11EdgeS005G012082TAtanRatio := by
  have hBridge1 : q11EdgeS005G012082TAtanReduced = N3.frac (250000000) (312365117) := by simp only [q11EdgeS005G012082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G012082TAtanRatio = N3.frac (62904649) (1999460468) := by simp only [q11EdgeS005G012082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G012082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G012082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G012082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G012082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1249460468 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((250000000 : Int) * 4 - (3 : Int) * 312365117) * (1249460468 : Int) = (62904649 : Int) * 312365117 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G012082TAtanReduced - ((q11EdgeS005G012082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (62904649) (1249460468) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (250000000 : Int) * (3 : Int) * (312365117 : Int) = (187500000 : Int) * 312365117 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G012082TAtanReduced * ((q11EdgeS005G012082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (187500000) (312365117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 312365117 + (187500000 : Int) * 1) * (312365117 : Int) = (499865117 : Int) * 1 * 312365117 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G012082TAtanReduced * ((q11EdgeS005G012082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (499865117) (312365117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1249460468 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (312365117 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1999460468 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (499865117 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (62904649 : Int) * 312365117 * (1999460468 : Int) = (62904649 : Int) * 1249460468 * (499865117 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G012082TAtanReduced - ((q11EdgeS005G012082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082TAtanReduced * ((q11EdgeS005G012082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (62904649) (1999460468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1999460468 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1999460468 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (62904649 : Int) * 1999460468 = (62904649 : Int) * 1999460468 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082TAtanReduced - ((q11EdgeS005G012082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082TAtanReduced * ((q11EdgeS005G012082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082TAtanDown_exact : rdn q11EdgeS005G012082TAtanRatio = q11EdgeS005G012082TAtanDown := by
  have hBridge1 : q11EdgeS005G012082TAtanRatio = N3.frac (62904649) (1999460468) := by simp only [q11EdgeS005G012082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (1999460468 : Nat) := by decide +kernel
  have hInt3 : (34591528126 : Int) * 1999460468 ≤ (62904649 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (62904649 : Int) * 1099511627776 < ((34591528126 : Int)+1) * 1999460468 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G012082TAtanRatio * (1099511627776 : Rat)⌋ = (34591528126 : Int) := N3.floor_mul (34591528126 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G012082TAtanRatio) = N3.frac (34591528126) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34591528126 : Int) * 549755813888 = (17295764063 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G012082TAtanRatio) = q11EdgeS005G012082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G012082TAtanUp_exact : rup q11EdgeS005G012082TAtanRatio = q11EdgeS005G012082TAtanUp := by
  have hBridge1 : q11EdgeS005G012082TAtanRatio = N3.frac (62904649) (1999460468) := by simp only [q11EdgeS005G012082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G012082TAtanRatio) = N3.frac (-62904649) (1999460468) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (62904649) (1999460468))
  have hInt3 : 0 < (1999460468 : Nat) := by decide +kernel
  have hInt4 : (-34591528127 : Int) * 1999460468 ≤ (-62904649 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-62904649 : Int) * 1099511627776 < ((-34591528127 : Int)+1) * 1999460468 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G012082TAtanRatio) * (1099511627776 : Rat)⌋ = (-34591528127 : Int) := N3.floor_mul (-34591528127 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G012082TAtanRatio) = N3.frac (34591528127) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082TAtanUp = N3.frac (34591528127) (1099511627776) := by simp only [q11EdgeS005G012082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34591528127 : Int) * 1099511627776 = (34591528127 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G012082TAtanRatio) = q11EdgeS005G012082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G012082TAtanH0 : Rat := ((8734907767609943053672284265692155075865837464902831561827624862216578978935670641008528839510988962577602745282920123397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G012082TAtanH1 : Rat := ((9631253697631886558404444165498628794623475930681570489820465781093201187141225579701525555130427 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G012082TAtanH2 : Rat := ((19118125444285734427471909367158094223272059516822473688531111230504002437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G012082TAtanH3 : Rat := ((9036085405419389662683615845256933334565963788735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G012082TAtanH4 : Rat := ((3321853712849523570030263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G012082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082TAtanP1 : Rat := ((299143454522962267969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G012082TAtanP2 : Rat := ((89486806383931594577329983571280163384961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G012082TAtanP3 : Rat := ((26769392395916770521433815842391113437603749611794076586614209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G012082TAtanP4 : Rat := ((8007888516795260389827829790343948351297338077483648072582538248473734805480971521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G012082TAtanP5 : Rat := ((2395507434348894744228644389901857482396264099872832377426174040285142987360109158669755452495659510849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G012082TAtanP6 : Rat := ((716600369246566615674701616803240411937226349851922804588488077002598993092811743666803277132228296607054271367998200695681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G012082TAtanH6_exact : hsum (-q11EdgeS005G012082TAtanDown ^ 2) 6 0 = q11EdgeS005G012082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G012082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G012082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G012082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G012082TAtanH5_exact : hsum (-q11EdgeS005G012082TAtanDown ^ 2) 5 1 = q11EdgeS005G012082TAtanH5 := by
  have hBridge1 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (-299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-299143454522962267969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH6)) = q11EdgeS005G012082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G012082TAtanDown ^ 2) 5 0 q11EdgeS005G012082TAtanH6 q11EdgeS005G012082TAtanH5
    q11EdgeS005G012082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_dcda01902926ff6f : q11EdgeS005G012082TAtanH4 = N3.frac (3321853712849523570030263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanH4_exact : hsum (-q11EdgeS005G012082TAtanDown ^ 2) 4 2 = q11EdgeS005G012082TAtanH4 := by
  have hBridge1 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (-299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-299143454522962267969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-299143454522962267969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH5) = N3.frac (-299143454522962267969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-299143454522962267969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321853712849523570030263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH5)) = N3.frac (3321853712849523570030263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082TAtanH4 = N3.frac (3321853712849523570030263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dcda01902926ff6f
  have hInt23 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (3321853712849523570030263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321853712849523570030263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH5)) = q11EdgeS005G012082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G012082TAtanDown ^ 2) 4 1 q11EdgeS005G012082TAtanH5 q11EdgeS005G012082TAtanH4
    q11EdgeS005G012082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_469344ba54f77314 : q11EdgeS005G012082TAtanH3 = N3.frac (9036085405419389662683615845256933334565963788735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanH3_exact : hsum (-q11EdgeS005G012082TAtanDown ^ 2) 3 3 = q11EdgeS005G012082TAtanH3 := by
  have hBridge1 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (-299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082TAtanH4 = N3.frac (3321853712849523570030263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dcda01902926ff6f
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-299143454522962267969 : Int) * (3321853712849523570030263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-993710795081734814526293882152549936445545847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH4) = N3.frac (-993710795081734814526293882152549936445545847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-993710795081734814526293882152549936445545847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036085405419389662683615845256933334565963788735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH4)) = N3.frac (9036085405419389662683615845256933334565963788735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082TAtanH3 = N3.frac (9036085405419389662683615845256933334565963788735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_469344ba54f77314
  have hInt23 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (9036085405419389662683615845256933334565963788735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036085405419389662683615845256933334565963788735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH4)) = q11EdgeS005G012082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G012082TAtanDown ^ 2) 3 2 q11EdgeS005G012082TAtanH4 q11EdgeS005G012082TAtanH3
    q11EdgeS005G012082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_28f0e720bb6a4139 : q11EdgeS005G012082TAtanH2 = N3.frac (19118125444285734427471909367158094223272059516822473688531111230504002437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanH2_exact : hsum (-q11EdgeS005G012082TAtanDown ^ 2) 2 4 = q11EdgeS005G012082TAtanH2 := by
  have hBridge1 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (-299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082TAtanH3 = N3.frac (9036085405419389662683615845256933334565963788735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_469344ba54f77314
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-299143454522962267969 : Int) * (9036085405419389662683615845256933334565963788735 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2703085803541678259446776614764066184482910806767568475881183573529215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH3) = N3.frac (-2703085803541678259446776614764066184482910806767568475881183573529215) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2703085803541678259446776614764066184482910806767568475881183573529215 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118125444285734427471909367158094223272059516822473688531111230504002437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH3)) = N3.frac (19118125444285734427471909367158094223272059516822473688531111230504002437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082TAtanH2 = N3.frac (19118125444285734427471909367158094223272059516822473688531111230504002437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28f0e720bb6a4139
  have hInt23 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (19118125444285734427471909367158094223272059516822473688531111230504002437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118125444285734427471909367158094223272059516822473688531111230504002437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH3)) = q11EdgeS005G012082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G012082TAtanDown ^ 2) 2 3 q11EdgeS005G012082TAtanH3 q11EdgeS005G012082TAtanH2
    q11EdgeS005G012082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_aa791fd1ffddfe78 : q11EdgeS005G012082TAtanH1 = N3.frac (9631253697631886558404444165498628794623475930681570489820465781093201187141225579701525555130427) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanH1_exact : hsum (-q11EdgeS005G012082TAtanDown ^ 2) 1 5 = q11EdgeS005G012082TAtanH1 := by
  have hBridge1 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (-299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082TAtanH2 = N3.frac (19118125444285734427471909367158094223272059516822473688531111230504002437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28f0e720bb6a4139
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-299143454522962267969 : Int) * (19118125444285734427471909367158094223272059516822473688531111230504002437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5719062089406977401220172883530159931694863544733999589038347948454216283148776847385423040453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH2) = N3.frac (-5719062089406977401220172883530159931694863544733999589038347948454216283148776847385423040453) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5719062089406977401220172883530159931694863544733999589038347948454216283148776847385423040453 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631253697631886558404444165498628794623475930681570489820465781093201187141225579701525555130427 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH2)) = N3.frac (9631253697631886558404444165498628794623475930681570489820465781093201187141225579701525555130427) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082TAtanH1 = N3.frac (9631253697631886558404444165498628794623475930681570489820465781093201187141225579701525555130427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aa791fd1ffddfe78
  have hInt23 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (9631253697631886558404444165498628794623475930681570489820465781093201187141225579701525555130427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631253697631886558404444165498628794623475930681570489820465781093201187141225579701525555130427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH2)) = q11EdgeS005G012082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G012082TAtanDown ^ 2) 1 4 q11EdgeS005G012082TAtanH2 q11EdgeS005G012082TAtanH1
    q11EdgeS005G012082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_6f2590f1bf172ccc : q11EdgeS005G012082TAtanH0 = N3.frac (8734907767609943053672284265692155075865837464902831561827624862216578978935670641008528839510988962577602745282920123397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanH0_exact : hsum (-q11EdgeS005G012082TAtanDown ^ 2) 0 6 = q11EdgeS005G012082TAtanH0 := by
  have hBridge1 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (-299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082TAtanH1 = N3.frac (9631253697631886558404444165498628794623475930681570489820465781093201187141225579701525555130427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aa791fd1ffddfe78
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-299143454522962267969 : Int) * (9631253697631886558404444165498628794623475930681570489820465781093201187141225579701525555130427 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2881126502496656442715666915692721548645515715585891256588683108952281111550784178698845172289929927675077847519392763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH1) = N3.frac (-2881126502496656442715666915692721548645515715585891256588683108952281111550784178698845172289929927675077847519392763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2881126502496656442715666915692721548645515715585891256588683108952281111550784178698845172289929927675077847519392763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734907767609943053672284265692155075865837464902831561827624862216578978935670641008528839510988962577602745282920123397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH1)) = N3.frac (8734907767609943053672284265692155075865837464902831561827624862216578978935670641008528839510988962577602745282920123397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082TAtanH0 = N3.frac (8734907767609943053672284265692155075865837464902831561827624862216578978935670641008528839510988962577602745282920123397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6f2590f1bf172ccc
  have hInt23 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8734907767609943053672284265692155075865837464902831561827624862216578978935670641008528839510988962577602745282920123397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734907767609943053672284265692155075865837464902831561827624862216578978935670641008528839510988962577602745282920123397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G012082TAtanDown ^ 2)) * q11EdgeS005G012082TAtanH1)) = q11EdgeS005G012082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G012082TAtanDown ^ 2) 0 5 q11EdgeS005G012082TAtanH1 q11EdgeS005G012082TAtanH0
    q11EdgeS005G012082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G012082TAtanP0_exact : (q11EdgeS005G012082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G012082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_fccfd3c614d191ba : q11EdgeS005G012082TAtanP1 = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanP1_exact : (q11EdgeS005G012082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082TAtanP1 := by
  have hBridge1 : q11EdgeS005G012082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge9 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (299143454522962267969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G012082TAtanP0 * (q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G012082TAtanP1 = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fccfd3c614d191ba
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299143454522962267969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (299143454522962267969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082TAtanP0 * (q11EdgeS005G012082TAtanDown ^ 2)) = q11EdgeS005G012082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082TAtanDown ^ 2) 0 q11EdgeS005G012082TAtanP0 q11EdgeS005G012082TAtanP1 q11EdgeS005G012082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_403c9ae989a1ffb6 : q11EdgeS005G012082TAtanP2 = N3.frac (89486806383931594577329983571280163384961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanP2_exact : (q11EdgeS005G012082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082TAtanP2 := by
  have hBridge1 : q11EdgeS005G012082TAtanP1 = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fccfd3c614d191ba
  have hBridge2 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge9 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (299143454522962267969 : Int) * (299143454522962267969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (89486806383931594577329983571280163384961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G012082TAtanP1 * (q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (89486806383931594577329983571280163384961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G012082TAtanP2 = N3.frac (89486806383931594577329983571280163384961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_403c9ae989a1ffb6
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89486806383931594577329983571280163384961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (89486806383931594577329983571280163384961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082TAtanP1 * (q11EdgeS005G012082TAtanDown ^ 2)) = q11EdgeS005G012082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082TAtanDown ^ 2) 1 q11EdgeS005G012082TAtanP1 q11EdgeS005G012082TAtanP2 q11EdgeS005G012082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_caa6b77c1c548c51 : q11EdgeS005G012082TAtanP3 = N3.frac (26769392395916770521433815842391113437603749611794076586614209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanP3_exact : (q11EdgeS005G012082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082TAtanP3 := by
  have hBridge1 : q11EdgeS005G012082TAtanP2 = N3.frac (89486806383931594577329983571280163384961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_403c9ae989a1ffb6
  have hBridge2 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge9 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (89486806383931594577329983571280163384961 : Int) * (299143454522962267969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (26769392395916770521433815842391113437603749611794076586614209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G012082TAtanP2 * (q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (26769392395916770521433815842391113437603749611794076586614209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G012082TAtanP3 = N3.frac (26769392395916770521433815842391113437603749611794076586614209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_caa6b77c1c548c51
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26769392395916770521433815842391113437603749611794076586614209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (26769392395916770521433815842391113437603749611794076586614209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082TAtanP2 * (q11EdgeS005G012082TAtanDown ^ 2)) = q11EdgeS005G012082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082TAtanDown ^ 2) 2 q11EdgeS005G012082TAtanP2 q11EdgeS005G012082TAtanP3 q11EdgeS005G012082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_c44f8523abe0754e : q11EdgeS005G012082TAtanP4 = N3.frac (8007888516795260389827829790343948351297338077483648072582538248473734805480971521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanP4_exact : (q11EdgeS005G012082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082TAtanP4 := by
  have hBridge1 : q11EdgeS005G012082TAtanP3 = N3.frac (26769392395916770521433815842391113437603749611794076586614209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_caa6b77c1c548c51
  have hBridge2 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge9 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (26769392395916770521433815842391113437603749611794076586614209 : Int) * (299143454522962267969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8007888516795260389827829790343948351297338077483648072582538248473734805480971521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G012082TAtanP3 * (q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (8007888516795260389827829790343948351297338077483648072582538248473734805480971521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G012082TAtanP4 = N3.frac (8007888516795260389827829790343948351297338077483648072582538248473734805480971521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c44f8523abe0754e
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8007888516795260389827829790343948351297338077483648072582538248473734805480971521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8007888516795260389827829790343948351297338077483648072582538248473734805480971521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082TAtanP3 * (q11EdgeS005G012082TAtanDown ^ 2)) = q11EdgeS005G012082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082TAtanDown ^ 2) 3 q11EdgeS005G012082TAtanP3 q11EdgeS005G012082TAtanP4 q11EdgeS005G012082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b203bdfecae4d08 : q11EdgeS005G012082TAtanP5 = N3.frac (2395507434348894744228644389901857482396264099872832377426174040285142987360109158669755452495659510849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanP5_exact : (q11EdgeS005G012082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082TAtanP5 := by
  have hBridge1 : q11EdgeS005G012082TAtanP4 = N3.frac (8007888516795260389827829790343948351297338077483648072582538248473734805480971521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c44f8523abe0754e
  have hBridge2 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge9 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (8007888516795260389827829790343948351297338077483648072582538248473734805480971521 : Int) * (299143454522962267969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2395507434348894744228644389901857482396264099872832377426174040285142987360109158669755452495659510849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G012082TAtanP4 * (q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (2395507434348894744228644389901857482396264099872832377426174040285142987360109158669755452495659510849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G012082TAtanP5 = N3.frac (2395507434348894744228644389901857482396264099872832377426174040285142987360109158669755452495659510849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b203bdfecae4d08
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2395507434348894744228644389901857482396264099872832377426174040285142987360109158669755452495659510849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2395507434348894744228644389901857482396264099872832377426174040285142987360109158669755452495659510849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082TAtanP4 * (q11EdgeS005G012082TAtanDown ^ 2)) = q11EdgeS005G012082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082TAtanDown ^ 2) 4 q11EdgeS005G012082TAtanP4 q11EdgeS005G012082TAtanP5 q11EdgeS005G012082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_0994c02c84ec3942 : q11EdgeS005G012082TAtanP6 = N3.frac (716600369246566615674701616803240411937226349851922804588488077002598993092811743666803277132228296607054271367998200695681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanP6_exact : (q11EdgeS005G012082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082TAtanP6 := by
  have hBridge1 : q11EdgeS005G012082TAtanP5 = N3.frac (2395507434348894744228644389901857482396264099872832377426174040285142987360109158669755452495659510849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b203bdfecae4d08
  have hBridge2 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (17295764063 : Int) * (17295764063 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (299143454522962267969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G012082TAtanDown ^ 2) = (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanDown) := pow_two q11EdgeS005G012082TAtanDown
  have hBridge9 : (q11EdgeS005G012082TAtanDown ^ 2) = N3.frac (299143454522962267969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2395507434348894744228644389901857482396264099872832377426174040285142987360109158669755452495659510849 : Int) * (299143454522962267969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (716600369246566615674701616803240411937226349851922804588488077002598993092811743666803277132228296607054271367998200695681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G012082TAtanP5 * (q11EdgeS005G012082TAtanDown ^ 2)) = N3.frac (716600369246566615674701616803240411937226349851922804588488077002598993092811743666803277132228296607054271367998200695681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G012082TAtanP6 = N3.frac (716600369246566615674701616803240411937226349851922804588488077002598993092811743666803277132228296607054271367998200695681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0994c02c84ec3942
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (716600369246566615674701616803240411937226349851922804588488077002598993092811743666803277132228296607054271367998200695681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (716600369246566615674701616803240411937226349851922804588488077002598993092811743666803277132228296607054271367998200695681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082TAtanP5 * (q11EdgeS005G012082TAtanDown ^ 2)) = q11EdgeS005G012082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082TAtanDown ^ 2) 5 q11EdgeS005G012082TAtanP5 q11EdgeS005G012082TAtanP6 q11EdgeS005G012082TAtanP5_exact hBridge19
def q11EdgeS005G012082TAtanSeries : QI := ⟨((593582501929865320154154384725035573665245358280729235469274671237760253427490821830631788592412213956127900455353335043726868305258678387957918115444905897 : Rat) / (45045 * 2 ^ 507)), ((593582501947030745465751889384689372861048997599535779471814226504464813302469921234096461100978269617962624791667086663190596870472484443250874191346575447 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G012082TAtanShifted : QI := ⟨((1214862359917534259528483727962479379621022460615749206513626823120921167384443529410265435738362483689254257447889385321896818194479570812191721206567589638327710681337177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1214862359919171282055269682370270236759107910592211307695651223956921402094716345252128937945787054919513054874479614048531609089282534718509914696119484180435403351323303 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G012082TAtanPositive : QI := ⟨((1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G012082TAtanValue : QI := ⟨((246247938093 : Rat) / 274877906944), ((492495876187 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_faa8c72e41ca837a : q11EdgeS005G012082TAtanSeries.lo = N3.frac (593582501929865320154154384725035573665245358280729235469274671237760253427490821830631788592412213956127900455353335043726868305258678387957918115444905897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_c478a137f168de0a : q11EdgeS005G012082TAtanSeries.hi = N3.frac (593582501947030745465751889384689372861048997599535779471814226504464813302469921234096461100978269617962624791667086663190596870472484443250874191346575447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G012082TAtanSeries_exact : atser q11EdgeS005G012082TAtanRatio = q11EdgeS005G012082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G012082TAtanRatio q11EdgeS005G012082TAtanDown q11EdgeS005G012082TAtanUp q11EdgeS005G012082TAtanH0 q11EdgeS005G012082TAtanP6 q11EdgeS005G012082TAtanSeries
    q11EdgeS005G012082TAtanDown_exact q11EdgeS005G012082TAtanUp_exact q11EdgeS005G012082TAtanH0_exact q11EdgeS005G012082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G012082TAtanSeries.lo = N3.frac (593582501929865320154154384725035573665245358280729235469274671237760253427490821830631788592412213956127900455353335043726868305258678387957918115444905897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_faa8c72e41ca837a
      have hBridge3 : q11EdgeS005G012082TAtanSeries.hi = N3.frac (593582501947030745465751889384689372861048997599535779471814226504464813302469921234096461100978269617962624791667086663190596870472484443250874191346575447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c478a137f168de0a
      have hBridge4 : q11EdgeS005G012082TAtanDown = N3.frac (17295764063) (549755813888) := by simp only [q11EdgeS005G012082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G012082TAtanUp = N3.frac (34591528127) (1099511627776) := by simp only [q11EdgeS005G012082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G012082TAtanH0 = N3.frac (8734907767609943053672284265692155075865837464902831561827624862216578978935670641008528839510988962577602745282920123397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6f2590f1bf172ccc
      have hBridge7 : q11EdgeS005G012082TAtanP6 = N3.frac (716600369246566615674701616803240411937226349851922804588488077002598993092811743666803277132228296607054271367998200695681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0994c02c84ec3942
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 549755813888 ≤ (17295764063 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (17295764063 : Int) * (8734907767609943053672284265692155075865837464902831561827624862216578978935670641008528839510988962577602745282920123397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (151076903860647608469181574381678719582183390234865417914000396692570833226676806261559487178913257392539353410554472637949358082011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanH0) = N3.frac (151076903860647608469181574381678719582183390234865417914000396692570833226676806261559487178913257392539353410554472637949358082011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (17295764063 : Int) * (716600369246566615674701616803240411937226349851922804588488077002598993092811743666803277132228296607054271367998200695681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (12394150913947297257522036722153482458733195713665551815051743585725528422334638579736663966714223871567994099017273127841021039111903 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanP6) = N3.frac (12394150913947297257522036722153482458733195713665551815051743585725528422334638579736663966714223871567994099017273127841021039111903) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (12394150913947297257522036722153482458733195713665551815051743585725528422334638579736663966714223871567994099017273127841021039111903 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (12394150913947297257522036722153482458733195713665551815051743585725528422334638579736663966714223871567994099017273127841021039111903 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (12394150913947297257522036722153482458733195713665551815051743585725528422334638579736663966714223871567994099017273127841021039111903) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((151076903860647608469181574381678719582183390234865417914000396692570833226676806261559487178913257392539353410554472637949358082011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (12394150913947297257522036722153482458733195713665551815051743585725528422334638579736663966714223871567994099017273127841021039111903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (593582501929865320154154384725035573665245358280729235469274671237760253427490821830631788592412213956127900455353335043726868305258678387957918115444905897 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanH0) - ((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (593582501929865320154154384725035573665245358280729235469274671237760253427490821830631788592412213956127900455353335043726868305258678387957918115444905897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((151076903860647608469181574381678719582183390234865417914000396692570833226676806261559487178913257392539353410554472637949358082011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (12394150913947297257522036722153482458733195713665551815051743585725528422334638579736663966714223871567994099017273127841021039111903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (593582501929865320240045850558690343659873072765252868908295717533462527505799404879709700559191259313702981744682906473693067411448381163896193916490393687 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanH0) + ((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (593582501929865320240045850558690343659873072765252868908295717533462527505799404879709700559191259313702981744682906473693067411448381163896193916490393687) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((34591528127 : Int) * 549755813888 - (17295764063 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have hBridge46 : (q11EdgeS005G012082TAtanUp - q11EdgeS005G012082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((593582501929865320240045850558690343659873072765252868908295717533462527505799404879709700559191259313702981744682906473693067411448381163896193916490393687 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (593582501947030745465751889384689372861048997599535779471814226504464813302469921234096461100978269617962624791667086663190596870472484443250874191346575447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanH0) + ((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G012082TAtanUp - q11EdgeS005G012082TAtanDown)) = N3.frac (593582501947030745465751889384689372861048997599535779471814226504464813302469921234096461100978269617962624791667086663190596870472484443250874191346575447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (593582501929865320154154384725035573665245358280729235469274671237760253427490821830631788592412213956127900455353335043726868305258678387957918115444905897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (593582501929865320154154384725035573665245358280729235469274671237760253427490821830631788592412213956127900455353335043726868305258678387957918115444905897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanH0) - ((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G012082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (593582501947030745465751889384689372861048997599535779471814226504464813302469921234096461100978269617962624791667086663190596870472484443250874191346575447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (593582501947030745465751889384689372861048997599535779471814226504464813302469921234096461100978269617962624791667086663190596870472484443250874191346575447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanH0) + ((q11EdgeS005G012082TAtanDown * q11EdgeS005G012082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G012082TAtanUp - q11EdgeS005G012082TAtanDown)) = q11EdgeS005G012082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_003433b495c4e9da : q11EdgeS005G012082TAtanShifted.lo = N3.frac (1214862359917534259528483727962479379621022460615749206513626823120921167384443529410265435738362483689254257447889385321896818194479570812191721206567589638327710681337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_b1d403f7cb431651 : q11EdgeS005G012082TAtanShifted.hi = N3.frac (1214862359919171282055269682370270236759107910592211307695651223956921402094716345252128937945787054919513054874479614048531609089282534718509914696119484180435403351323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G012082TAtanShifted_exact : atanS q11EdgeS005G012082TAtanReduced = q11EdgeS005G012082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G012082TAtanReduced q11EdgeS005G012082TAtanRatio q11EdgeS005G012082TAtanIndex q11EdgeS005G012082TAtanSeries q11EdgeS005G012082TAtanShifted
    q11EdgeS005G012082TAtanIndex_exact q11EdgeS005G012082TAtanRatio_exact q11EdgeS005G012082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G012082TAtanShifted.lo = N3.frac (1214862359917534259528483727962479379621022460615749206513626823120921167384443529410265435738362483689254257447889385321896818194479570812191721206567589638327710681337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_003433b495c4e9da
      have hBridge3 : q11EdgeS005G012082TAtanShifted.hi = N3.frac (1214862359919171282055269682370270236759107910592211307695651223956921402094716345252128937945787054919513054874479614048531609089282534718509914696119484180435403351323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1d403f7cb431651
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
      have hBridge22 : q11EdgeS005G012082TAtanSeries.lo = N3.frac (593582501929865320154154384725035573665245358280729235469274671237760253427490821830631788592412213956127900455353335043726868305258678387957918115444905897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_faa8c72e41ca837a
      have hBridge23 : q11EdgeS005G012082TAtanSeries.hi = N3.frac (593582501947030745465751889384689372861048997599535779471814226504464813302469921234096461100978269617962624791667086663190596870472484443250874191346575447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c478a137f168de0a
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (593582501929865320154154384725035573665245358280729235469274671237760253427490821830631788592412213956127900455353335043726868305258678387957918115444905897 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1214862359917534259528483727962479379621022460615749206513626823120921167384443529410265435738362483689254257447889385321896818194479570812191721206567589638327710681337177 : Int) * 500000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G012082TAtanSeries.lo) = N3.frac (1214862359917534259528483727962479379621022460615749206513626823120921167384443529410265435738362483689254257447889385321896818194479570812191721206567589638327710681337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (593582501947030745465751889384689372861048997599535779471814226504464813302469921234096461100978269617962624791667086663190596870472484443250874191346575447 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1214862359919171282055269682370270236759107910592211307695651223956921402094716345252128937945787054919513054874479614048531609089282534718509914696119484180435403351323303 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G012082TAtanSeries.hi) = N3.frac (1214862359919171282055269682370270236759107910592211307695651223956921402094716345252128937945787054919513054874479614048531609089282534718509914696119484180435403351323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (1214862359917534259528483727962479379621022460615749206513626823120921167384443529410265435738362483689254257447889385321896818194479570812191721206567589638327710681337177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1214862359917534259528483727962479379621022460615749206513626823120921167384443529410265435738362483689254257447889385321896818194479570812191721206567589638327710681337177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G012082TAtanSeries.lo) = q11EdgeS005G012082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (1214862359919171282055269682370270236759107910592211307695651223956921402094716345252128937945787054919513054874479614048531609089282534718509914696119484180435403351323303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1214862359919171282055269682370270236759107910592211307695651223956921402094716345252128937945787054919513054874479614048531609089282534718509914696119484180435403351323303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G012082TAtanSeries.hi) = q11EdgeS005G012082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G012082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_420af14dc5ece87d : q11EdgeS005G012082TAtanPositive.lo = N3.frac (1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd5e871fa7f6b6a6 : q11EdgeS005G012082TAtanPositive.hi = N3.frac (1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082TAtanPositive_exact : atanP q11EdgeS005G012082TAtanMagnitude = q11EdgeS005G012082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082TAtanMagnitude q11EdgeS005G012082TAtanReduced q11EdgeS005G012082TAtanShifted q11EdgeS005G012082TAtanPositive q11EdgeS005G012082TAtanReduced_exact q11EdgeS005G012082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G012082TAtanMagnitude = N3.frac (312365117) (250000000) := by simp only [q11EdgeS005G012082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082TAtanShifted.lo = N3.frac (1214862359917534259528483727962479379621022460615749206513626823120921167384443529410265435738362483689254257447889385321896818194479570812191721206567589638327710681337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_003433b495c4e9da
  have hBridge3 : q11EdgeS005G012082TAtanShifted.hi = N3.frac (1214862359919171282055269682370270236759107910592211307695651223956921402094716345252128937945787054919513054874479614048531609089282534718509914696119484180435403351323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1d403f7cb431651
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 250000000 < (312365117 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G012082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1214862359919171282055269682370270236759107910592211307695651223956921402094716345252128937945787054919513054874479614048531609089282534718509914696119484180435403351323303 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082TAtanShifted.hi) = N3.frac (1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1214862359917534259528483727962479379621022460615749206513626823120921167384443529410265435738362483689254257447889385321896818194479570812191721206567589638327710681337177 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082TAtanShifted.lo) = N3.frac (1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G012082TAtanPositive.lo = N3.frac (1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_420af14dc5ece87d
  have hBridge46 : q11EdgeS005G012082TAtanPositive.hi = N3.frac (1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd5e871fa7f6b6a6
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082TAtanShifted.hi) = q11EdgeS005G012082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082TAtanShifted.lo) = q11EdgeS005G012082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G012082TAtanValue_exact : atanI q11LiteralS005G012082T = q11EdgeS005G012082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G012082T q11EdgeS005G012082TAtanMagnitude q11EdgeS005G012082TAtanPositive q11EdgeS005G012082TAtanValue q11EdgeS005G012082TAtanMagnitude_exact q11EdgeS005G012082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G012082T = N3.frac (312365117) (250000000) := by simp only [q11LiteralS005G012082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082TAtanPositive.lo = N3.frac (1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_420af14dc5ece87d
  have hBridge3 : q11EdgeS005G012082TAtanPositive.hi = N3.frac (1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd5e871fa7f6b6a6
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 250000000 ≤ (312365117 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G012082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (984991752372 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 488825545354835669260871820106830634164859637277977995364407350575760980775604712574868781212363902854106293806608662862860398966312581128745264749568297478395831204708352 rfl
  have hInt11 : (1612453677490557347091821214585955160815285743452213320952759704591982059109470868201070030279296850291262924861586437515217074438516793334115057469238785368329845639417177 : Int) * 1099511627776 < ((984991752372 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1311099746792157867540203984258394021738444085427220410913361932577197354906140469611616830467572043909342078831647482139705413058948741260014299767807702521604168795291647 rfl
  have hBridge12 : (rdn q11EdgeS005G012082TAtanPositive.lo) = N3.frac (984991752372) 1099511627776 := root129_rdn_cert (984991752372 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((984991752374 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 488825566235441364122309511371718973890705109894497042266917504150477549032688013954660015424679588780167227453201176370621178375372871823226476106908346286329696782123007 rfl
  have hInt15 : (1612453677492194369627606795454480985637376572450501545414300624041508285851132530458698324165130147432454150346576345975669107196511037965446080018916986522381336131990183 : Int) * 1099511627776 ≤ (984991752374 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1311099725911552172678766292993505682012598612810701364010851779002480786649057168231825596255256357983281145185054968631944633649888450565533088410467653713670303217876992 rfl
  have hBridge16 : (rup q11EdgeS005G012082TAtanPositive.hi) = N3.frac (984991752374) 1099511627776 := root129_rup_cert (984991752374 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G012082TAtanValue.lo = N3.frac (246247938093) (274877906944) := by simp only [q11EdgeS005G012082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G012082TAtanValue.hi = N3.frac (492495876187) (549755813888) := by simp only [q11EdgeS005G012082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (984991752372 : Int) * 274877906944 = (246247938093 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G012082TAtanPositive.lo) = q11EdgeS005G012082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (984991752374 : Int) * 549755813888 = (492495876187 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G012082TAtanPositive.hi) = q11EdgeS005G012082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G012082T : QI := ⟨((246247938093 : Rat) / 137438953472), ((492495876187 : Rat) / 274877906944)⟩
theorem q11EdgeS005G012082T_exact : smul 2 (atanI q11LiteralS005G012082T) = q11EdgeS005G012082T := by
  exact q11TFromAtan082_exact q11LiteralS005G012082T q11EdgeS005G012082TAtanValue q11EdgeS005G012082T q11EdgeS005G012082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G012082TAtanValue.lo = N3.frac (246247938093) (274877906944) := by simp only [q11EdgeS005G012082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G012082TAtanValue.hi = N3.frac (492495876187) (549755813888) := by simp only [q11EdgeS005G012082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G012082T.lo = N3.frac (246247938093) (137438953472) := by simp only [q11EdgeS005G012082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G012082T.hi = N3.frac (492495876187) (274877906944) := by simp only [q11EdgeS005G012082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (246247938093 : Int) * (137438953472 : Int) = (246247938093 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G012082TAtanValue.lo) = N3.frac (246247938093) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (246247938093 : Int) * 137438953472 = (246247938093 : Int) * 137438953472 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G012082TAtanValue.lo) = q11EdgeS005G012082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (492495876187 : Int) * (274877906944 : Int) = (492495876187 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G012082TAtanValue.hi) = N3.frac (492495876187) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (492495876187 : Int) * 274877906944 = (492495876187 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G012082TAtanValue.hi) = q11EdgeS005G012082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
