/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.Edges08_08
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

def q11EdgeS005G029082PE : List EV := [q11EdgeS005G029082P00, q11EdgeS005G029082P01, q11EdgeS005G029082P02, q11EdgeS005G029082P03, q11EdgeS005G029082P04, q11EdgeS005G029082P05, q11EdgeS005G029082P06, q11EdgeS005G029082P07, q11EdgeS005G029082P08]
def q11EdgeS005G029082FE : List EV := [q11EdgeS005G029082F00, q11EdgeS005G029082F01, q11EdgeS005G029082F02, q11EdgeS005G029082F03, q11EdgeS005G029082F04]
theorem q11EdgeS005G029082PE_exact : q11PEdges q11EdgeS005G029082X q11EdgeS005G029082Y = q11EdgeS005G029082PE := by
  change [edge (q11EdgeS005G029082X - pinnedEdge 0) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X - pinnedEdge 1) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X - pinnedEdge 2) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X - pinnedEdge 3) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X - pinnedEdge 4) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X - pinnedEdge 5) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X - pinnedEdge 6) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X - pinnedEdge 7) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X - pinnedEdge 8) q11EdgeS005G029082Y] = q11EdgeS005G029082PE
  rw [q11EdgeS005G029082P00_exact, q11EdgeS005G029082P01_exact, q11EdgeS005G029082P02_exact, q11EdgeS005G029082P03_exact, q11EdgeS005G029082P04_exact, q11EdgeS005G029082P05_exact, q11EdgeS005G029082P06_exact, q11EdgeS005G029082P07_exact, q11EdgeS005G029082P08_exact]
  rfl
theorem q11EdgeS005G029082FE_exact : q11FEdges q11EdgeS005G029082X q11EdgeS005G029082Y = q11EdgeS005G029082FE := by
  change [edge (q11EdgeS005G029082X + frequencyEdge 0) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X + frequencyEdge 1) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X + frequencyEdge 2) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X + frequencyEdge 3) q11EdgeS005G029082Y, edge (q11EdgeS005G029082X + frequencyEdge 4) q11EdgeS005G029082Y] = q11EdgeS005G029082FE
  rw [q11EdgeS005G029082F00_exact, q11EdgeS005G029082F01_exact, q11EdgeS005G029082F02_exact, q11EdgeS005G029082F03_exact, q11EdgeS005G029082F04_exact]
  rfl
def q11EdgeS005G029082W : QI := ⟨((-329378985300982625781318345469652906405882899133 : Rat) / 193712886905448400158720000000000000000000000000), ((-1317515940527601575471532655683418218883406468633 : Rat) / 774851547621793600634880000000000000000000000000)⟩
def q11EdgeS005G029082D : QI := ⟨((62639512159116820689061397877899576350114057 : Rat) / 26448266158823888235003904000000000000000000), ((187918536718381166835996618233988475589772059 : Rat) / 79344798476471664705011712000000000000000000)⟩
theorem q11EdgeS005G029082WCore_exact : q11WIcore q11EdgeS005G029082X q11EdgeS005G029082PE q11EdgeS005G029082FE q11EdgeS005G029082E0 q11EdgeS005G029082E2 q11LiteralS005G029082FS48 = q11EdgeS005G029082W := by
  exact q11WICore082_exact q11EdgeS005G029082X q11EdgeS005G029082PE q11EdgeS005G029082FE q11EdgeS005G029082E0 q11EdgeS005G029082E2 q11LiteralS005G029082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G029082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G029082X = (Li2Lean.P0.Q11Data.N3.frac (30535431762552761) (1924364635402445000)) := by unfold q11EdgeS005G029082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G029082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17528939557) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (140231516465) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G029082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (201965367967) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (100982683985) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G029082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15628689119) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (250059025907) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G029082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (283202352219) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (283202352599) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G029082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (150609317425) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (150609317427) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G029082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (152274078417) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (304548156837) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G029082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (73479034417) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (293916137675) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G029082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (33768413483) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (135073653937) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G029082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (234071060319) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (117035530161) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G029082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-259911521679) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-64977880419) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G029082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-111638348649) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-111638348631) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G029082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (86455200159) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (691641601277) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G029082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1919735187847) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (959867593929) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G029082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (216024889421) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (3456398230767) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G029082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9978125919) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-9978125917) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G029082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-100413235893) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-200826471781) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G029082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-331812795909) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-331812795829) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G029082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((17528939557 : Int) * (549755813888) - (117035530161) * (137438953472)) * (549755813888) = (-46919771933) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (17528939557) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (117035530161) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-46919771933) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((140231516465 : Int) * (1099511627776) - (234071060319) * (1099511627776)) * (549755813888) = (-46919771927) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (140231516465) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (234071060319) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-46919771927) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-46919771933) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-46919771927) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-9978125919 : Int) * (1099511627776) - (-200826471781) * (1099511627776)) * (549755813888) = (95424172931) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-9978125919) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-200826471781) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (95424172931) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-9978125917 : Int) * (549755813888) - (-100413235893) * (1099511627776)) * (1099511627776) = (190848345869) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-9978125917) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-100413235893) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (190848345869) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082E0.g q11EdgeS005G029082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (95424172931) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (190848345869) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-46919771933 : Int) * (549755813888) + (95424172931) * (549755813888)) * (274877906944) = (24252200499) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-46919771933) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (95424172931) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (24252200499) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-46919771927 : Int) * (1099511627776) + (190848345869) * (549755813888)) * (1099511627776) = (97008802015) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-46919771927) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (190848345869) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (97008802015) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082E0.g q11EdgeS005G029082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24252200499) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (97008802015) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (1008921285965877084160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((30535431762552761 : Int) * (1257187716482548928405104471)) * (1008921285965877084160000000000000000000000000) = (38388769729372399806490901294915741854494431) * (1924364635402445000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (30535431762552761) (1924364635402445000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (38388769729372399806490901294915741854494431) (1008921285965877084160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (126115160745734635520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((30535431762552761 : Int) * (157148464642155793327314923)) * (126115160745734635520000000000000000000000000) = (4798596218670483518183262440426184250152403) * (1924364635402445000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (30535431762552761) (1924364635402445000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4798596218670483518183262440426184250152403) (126115160745734635520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (1924364635402445000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (1924364635402445000) ≤ (30535431762552761) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (30535431762552761) (1924364635402445000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G029082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (38388769729372399806490901294915741854494431) (1008921285965877084160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4798596218670483518183262440426184250152403) (126115160745734635520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0110 : ((-259911521679 : Int) * (1099511627776) - (-9978125917) * (1099511627776)) * (549755813888) = (-124966697881) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-259911521679) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-9978125917) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-124966697881) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-64977880419 : Int) * (1099511627776) - (-9978125919) * (274877906944)) * (1099511627776) = (-249933395757) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-64977880419) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-9978125919) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-249933395757) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F00.g q11EdgeS005G029082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-124966697881) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-249933395757) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (1008921285965877084160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (1008921285965877084160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((38388769729372399806490901294915741854494431 : Int) * (549755813888) + (-124966697881) * (1008921285965877084160000000000000000000000000)) * (1008921285965877084160000000000000000000000000) = (-190952254674407642044284860309393340176755569) * (1008921285965877084160000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (38388769729372399806490901294915741854494431) (1008921285965877084160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-124966697881) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-190952254674407642044284860309393340176755569) (1008921285965877084160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (126115160745734635520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (63057580372867317760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((4798596218670483518183262440426184250152403 : Int) * (1099511627776) + (-249933395757) * (126115160745734635520000000000000000000000000)) * (63057580372867317760000000000000000000000000) = (-11934515915614258180303136809238278114181611) * (126115160745734635520000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (4798596218670483518183262440426184250152403) (126115160745734635520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-249933395757) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-11934515915614258180303136809238278114181611) (63057580372867317760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G029082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F00.g q11EdgeS005G029082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-190952254674407642044284860309393340176755569) (1008921285965877084160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-11934515915614258180303136809238278114181611) (63057580372867317760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (1008921285965877084160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (1008921285965877084160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-190952254674407642044284860309393340176755569 : Int) * (2000000000000000000000) + (1693147180559945309417) * (1008921285965877084160000000000000000000000000)) * (1008921285965877084160000000000000000000000000) = (663173860695611909415558765887487134590604431) * (1008921285965877084160000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-190952254674407642044284860309393340176755569) (1008921285965877084160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (663173860695611909415558765887487134590604431) (1008921285965877084160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (63057580372867317760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (63057580372867317760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-11934515915614258180303136809238278114181611 : Int) * (1000000000000000000000) + (846573590279972654709) * (63057580372867317760000000000000000000000000)) * (63057580372867317760000000000000000000000000) = (41448366295011963785968618618253185217658389) * (63057580372867317760000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-11934515915614258180303136809238278114181611) (63057580372867317760000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41448366295011963785968618618253185217658389) (63057580372867317760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G029082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F00.g q11EdgeS005G029082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (663173860695611909415558765887487134590604431) (1008921285965877084160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41448366295011963785968618618253185217658389) (63057580372867317760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((17528939557 : Int) * (549755813888) - (100982683985) * (137438953472)) * (549755813888) = (-30866925757) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (17528939557) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (100982683985) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-30866925757) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((140231516465 : Int) * (1099511627776) - (201965367967) * (1099511627776)) * (549755813888) = (-30866925751) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (140231516465) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (201965367967) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-30866925751) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-30866925757) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-30866925751) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-30866925757)) * (51539607552000000000000) = (-216068480299) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-30866925757) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-216068480299) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-30866925751)) * (51539607552000000000000) = (-216068480257) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-30866925751) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-216068480257) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-216068480299) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-216068480257) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((201965367967 : Int) * (1099511627776) - (250059025907) * (1099511627776)) * (274877906944) = (-12023414485) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (201965367967) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (250059025907) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-12023414485) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((100982683985 : Int) * (68719476736) - (15628689119) * (549755813888)) * (549755813888) = (-24046828967) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (100982683985) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (15628689119) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-24046828967) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12023414485) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-24046828967) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-12023414485)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-12023414485) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-24046828967)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-24046828967) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((15628689119 : Int) * (1099511627776) - (283202352599) * (68719476736)) * (1099511627776) = (-33143326695) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (15628689119) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (283202352599) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-33143326695) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((250059025907 : Int) * (1099511627776) - (283202352219) * (1099511627776)) * (137438953472) = (-4142915789) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (250059025907) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (283202352219) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4142915789) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-33143326695) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-4142915789) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (1099511627776000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-33143326695)) * (1099511627776000000000) = (-9518998198663421589) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-33143326695) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-9518998198663421589) (1099511627776000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-4142915789)) * (2061584302080000000000) = (-17848121416243328617) * (15000000000) * (137438953472) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4142915789) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-17848121416243328617) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9518998198663421589) (1099511627776000000000)), (Li2Lean.P0.Q11Data.N3.frac (-17848121416243328617) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0325 : ((283202352219 : Int) * (549755813888) - (150609317427) * (1099511627776)) * (1099511627776) = (-18016282635) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (283202352219) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (150609317427) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-18016282635) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((283202352599 : Int) * (549755813888) - (150609317425) * (1099511627776)) * (1099511627776) = (-18016282251) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (283202352599) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (150609317425) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-18016282251) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-18016282635) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-18016282251) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-18016282635)) * (27487790694400000000000) = (-248551595727783440261) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-18016282635) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-248551595727783440261) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-18016282251)) * (137438953472000000000000) = (-1242757952150707981593) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-18016282251) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1242757952150707981593) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-248551595727783440261) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1242757952150707981593) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((150609317425 : Int) * (1099511627776) - (304548156837) * (549755813888)) * (1099511627776) = (-3329521987) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (150609317425) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (304548156837) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-3329521987) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((150609317427 : Int) * (549755813888) - (152274078417) * (549755813888)) * (274877906944) = (-832380495) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (150609317427) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (152274078417) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-832380495) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3329521987) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-832380495) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-3329521987)) * (8246337208320000000000) = (-17370395343313824119) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-3329521987) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-17370395343313824119) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (137438953472000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-832380495)) * (137438953472000000000) = (-289506588446570621) * (7500000000) * (274877906944) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-832380495) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-289506588446570621) (137438953472000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17370395343313824119) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-289506588446570621) (137438953472000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((152274078417 : Int) * (1099511627776) - (293916137675) * (549755813888)) * (1099511627776) = (10632019159) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (152274078417) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (293916137675) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10632019159) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((304548156837 : Int) * (274877906944) - (73479034417) * (1099511627776)) * (1099511627776) = (10632019169) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (304548156837) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (73479034417) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (10632019169) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10632019159) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (10632019169) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (10632019159)) * (103079215104000000000000) = (854970647342858632429) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10632019159) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (854970647342858632429) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (10632019169)) * (103079215104000000000000) = (854970648147005647739) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10632019169) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (854970648147005647739) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (854970647342858632429) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (854970648147005647739) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((73479034417 : Int) * (549755813888) - (135073653937) * (274877906944)) * (549755813888) = (11884414897) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (73479034417) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (135073653937) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (11884414897) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((293916137675 : Int) * (137438953472) - (33768413483) * (1099511627776)) * (1099511627776) = (23768829811) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (293916137675) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (33768413483) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (23768829811) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11884414897) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (23768829811) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (11884414897)) * (51539607552000000000000) = (1114163896581865585103) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11884414897) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1114163896581865585103) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (23768829811)) * (103079215104000000000000) = (2228327794757481170189) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (23768829811) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2228327794757481170189) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1114163896581865585103) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2228327794757481170189) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0533 : ((33768413483 : Int) * (549755813888) - (117035530161) * (137438953472)) * (549755813888) = (18038123771) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (33768413483) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (117035530161) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (18038123771) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((135073653937 : Int) * (1099511627776) - (234071060319) * (549755813888)) * (1099511627776) = (36076247555) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (135073653937) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (234071060319) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (36076247555) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P07.g q11EdgeS005G029082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18038123771) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (36076247555) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (18038123771)) * (51539607552000000000000) = (1691074103513211876229) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18038123771) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1691074103513211876229) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (36076247555)) * (20615843020800000000000) = (676429641649034750489) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (36076247555) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (676429641649034750489) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P07.g q11EdgeS005G029082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1691074103513211876229) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (676429641649034750489) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0577 : ((-111638348649 : Int) * (274877906944) - (-64977880419) * (1099511627776)) * (1099511627776) = (148273173027) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-111638348649) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-64977880419) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (148273173027) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-111638348631 : Int) * (1099511627776) - (-259911521679) * (1099511627776)) * (137438953472) = (18534146631) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-111638348631) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-259911521679) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (18534146631) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (148273173027) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (18534146631) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (148273173027)) * (68719476736000000000000) = (7211470426241615548119) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (148273173027) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7211470426241615548119) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (18534146631)) * (8589934592000000000000) = (901433803407872441707) * (187500000000) * (137438953472) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (18534146631) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (901433803407872441707) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7211470426241615548119) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (901433803407872441707) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0618 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((86455200159 : Int) * (1099511627776) - (-111638348631) * (137438953472)) * (1099511627776) = (803279949903) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (86455200159) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-111638348631) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (803279949903) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((691641601277 : Int) * (1099511627776) - (-111638348649) * (1099511627776)) * (549755813888) = (401639974963) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (691641601277) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-111638348649) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (401639974963) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F02.g q11EdgeS005G029082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (803279949903) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (401639974963) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (803279949903)) * (109951162777600000000000) = (17460057534582379264881) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (803279949903) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17460057534582379264881) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (401639974963)) * (164926744166400000000000) = (26190086302623459374503) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (401639974963) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (26190086302623459374503) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F02.g q11EdgeS005G029082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17460057534582379264881) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (26190086302623459374503) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((1919735187847 : Int) * (1099511627776) - (691641601277) * (1099511627776)) * (549755813888) = (614046793285) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1919735187847) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (691641601277) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (614046793285) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((959867593929 : Int) * (137438953472) - (86455200159) * (549755813888)) * (549755813888) = (614046793293) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (959867593929) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (86455200159) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (614046793293) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F03.g q11EdgeS005G029082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (614046793285) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (614046793293) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (614046793285)) * (54975581388800000000000) = (273763992847006194973) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (614046793285) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (273763992847006194973) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (614046793293)) * (274877906944000000000000) = (1368819964252864403577) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (614046793293) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1368819964252864403577) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F03.g q11EdgeS005G029082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (273763992847006194973) (54975581388800000000000)), (Li2Lean.P0.Q11Data.N3.frac (1368819964252864403577) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((216024889421 : Int) * (549755813888) - (959867593929) * (68719476736)) * (549755813888) = (768331521439) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (216024889421) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (959867593929) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (768331521439) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((3456398230767 : Int) * (1099511627776) - (1919735187847) * (1099511627776)) * (137438953472) = (192082880365) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (3456398230767) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1919735187847) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (192082880365) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F04.g q11EdgeS005G029082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (768331521439) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (192082880365) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (768331521439)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (768331521439) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (192082880365)) * (1) = (0) * (1) * (137438953472) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (192082880365) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F04.g q11EdgeS005G029082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (63057580372867317760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (63057580372867317760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((24252200499 : Int) * (63057580372867317760000000000000000000000000) - (41448366295011963785968618618253185217658389) * (274877906944)) * (63057580372867317760000000000000000000000000) = (-35884859576022933699591945039037181799689639) * (274877906944) * (63057580372867317760000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (24252200499) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (41448366295011963785968618618253185217658389) (63057580372867317760000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-35884859576022933699591945039037181799689639) (63057580372867317760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (1008921285965877084160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (1008921285965877084160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((97008802015 : Int) * (1008921285965877084160000000000000000000000000) - (663173860695611909415558765887487134590604431) * (1099511627776)) * (1008921285965877084160000000000000000000000000) = (-574157753174352865315785990714299878731229431) * (1099511627776) * (1008921285965877084160000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (97008802015) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (663173860695611909415558765887487134590604431) (1008921285965877084160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-574157753174352865315785990714299878731229431) (1008921285965877084160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082E0.g q11EdgeS005G029082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G029082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F00.g q11EdgeS005G029082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-35884859576022933699591945039037181799689639) (63057580372867317760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-574157753174352865315785990714299878731229431) (1008921285965877084160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (51539607552000000000000) + (-216068480299) * (1)) * (51539607552000000000000) = (-216068480299) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-216068480299) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-216068480299) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (51539607552000000000000) + (-216068480257) * (1)) * (51539607552000000000000) = (-216068480257) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-216068480257) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-216068480257) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-216068480299) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-216068480257) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-216068480299 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (-216068480299) * (51539607552000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-216068480299) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-216068480299) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-216068480257 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (-216068480257) * (51539607552000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-216068480257) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-216068480257) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-216068480299) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-216068480257) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (1099511627776000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-216068480299 : Int) * (1099511627776000000000) + (-9518998198663421589) * (51539607552000000000000)) * (412316860416000000000000) = (-3569624326227330938267) * (51539607552000000000000) * (1099511627776000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-216068480299) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-9518998198663421589) (1099511627776000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3569624326227330938267) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-216068480257 : Int) * (2061584302080000000000) + (-17848121416243328617) * (51539607552000000000000)) * (25769803776000000000000) = (-223101517811075847841) * (51539607552000000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-216068480257) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-17848121416243328617) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-223101517811075847841) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3569624326227330938267) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-223101517811075847841) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-3569624326227330938267 : Int) * (27487790694400000000000) + (-248551595727783440261) * (412316860416000000000000)) * (206158430208000000000000) = (-3648949131072041271091) * (412316860416000000000000) * (27487790694400000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-3569624326227330938267) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-248551595727783440261) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3648949131072041271091) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-223101517811075847841 : Int) * (137438953472000000000000) + (-1242757952150707981593) * (25769803776000000000000)) * (82463372083200000000000) = (-1459579628285867502047) * (25769803776000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-223101517811075847841) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1242757952150707981593) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1459579628285867502047) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3648949131072041271091) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1459579628285867502047) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-3648949131072041271091 : Int) * (8246337208320000000000) + (-17370395343313824119) * (206158430208000000000000)) * (34359738368000000000000) = (-680534835775814479011) * (206158430208000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-3648949131072041271091) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-17370395343313824119) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-680534835775814479011) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (137438953472000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-1459579628285867502047 : Int) * (137438953472000000000) + (-289506588446570621) * (82463372083200000000000)) * (82463372083200000000000) = (-1633283581353809874647) * (82463372083200000000000) * (137438953472000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-1459579628285867502047) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-289506588446570621) (137438953472000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1633283581353809874647) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-680534835775814479011) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1633283581353809874647) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-680534835775814479011 : Int) * (103079215104000000000000) + (854970647342858632429) * (34359738368000000000000)) * (25769803776000000000000) = (-296658464996146201151) * (34359738368000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-680534835775814479011) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (854970647342858632429) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-296658464996146201151) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-1633283581353809874647 : Int) * (103079215104000000000000) + (854970648147005647739) * (82463372083200000000000)) * (412316860416000000000000) = (-4746535314181026782279) * (82463372083200000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-1633283581353809874647) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (854970648147005647739) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4746535314181026782279) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-296658464996146201151) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4746535314181026782279) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-296658464996146201151 : Int) * (51539607552000000000000) + (1114163896581865585103) * (25769803776000000000000)) * (51539607552000000000000) = (520846966589573182801) * (25769803776000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-296658464996146201151) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1114163896581865585103) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (520846966589573182801) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-4746535314181026782279 : Int) * (103079215104000000000000) + (2228327794757481170189) * (412316860416000000000000)) * (137438953472000000000000) = (1388925288282965966159) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-4746535314181026782279) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2228327794757481170189) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1388925288282965966159) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (520846966589573182801) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1388925288282965966159) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((520846966589573182801 : Int) * (51539607552000000000000) + (1691074103513211876229) * (51539607552000000000000)) * (5153960755200000000000) = (221192107010278505903) * (51539607552000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (520846966589573182801) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1691074103513211876229) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (221192107010278505903) (5153960755200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((1388925288282965966159 : Int) * (20615843020800000000000) + (676429641649034750489) * (137438953472000000000000)) * (412316860416000000000000) = (17695368697829592908257) * (137438953472000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (1388925288282965966159) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (676429641649034750489) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17695368697829592908257) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P07.g q11EdgeS005G029082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (221192107010278505903) (5153960755200000000000)), (Li2Lean.P0.Q11Data.N3.frac (17695368697829592908257) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (2576980377600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (221192107010278505903)) * (2576980377600000000000) = (221192107010278505903) * (1) * (5153960755200000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (221192107010278505903) (5153960755200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (221192107010278505903) (2576980377600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (17695368697829592908257)) * (206158430208000000000000) = (17695368697829592908257) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17695368697829592908257) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17695368697829592908257) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P07.g q11EdgeS005G029082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (221192107010278505903) (2576980377600000000000)), (Li2Lean.P0.Q11Data.N3.frac (17695368697829592908257) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (63057580372867317760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (96856443452724200079360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-35884859576022933699591945039037181799689639 : Int) * (206158430208000000000000) - (17695368697829592908257) * (63057580372867317760000000000000000000000000)) * (96856443452724200079360000000000000000000000000) = (-63432704302059967008445932855634570317809613629) * (63057580372867317760000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-35884859576022933699591945039037181799689639) (63057580372867317760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17695368697829592908257) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-63432704302059967008445932855634570317809613629) (96856443452724200079360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (1008921285965877084160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (2576980377600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (6053527715795262504960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-574157753174352865315785990714299878731229431 : Int) * (2576980377600000000000) - (221192107010278505903) * (1008921285965877084160000000000000000000000000)) * (6053527715795262504960000000000000000000000000) = (-3964544014603652831257659637783275877611985961) * (1008921285965877084160000000000000000000000000) * (2576980377600000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-574157753174352865315785990714299878731229431) (1008921285965877084160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (221192107010278505903) (2576980377600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3964544014603652831257659637783275877611985961) (6053527715795262504960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082E0.g q11EdgeS005G029082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G029082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F00.g q11EdgeS005G029082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P07.g q11EdgeS005G029082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-63432704302059967008445932855634570317809613629) (96856443452724200079360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3964544014603652831257659637783275877611985961) (6053527715795262504960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (68719476736000000000000) + (7211470426241615548119) * (1)) * (68719476736000000000000) = (7211470426241615548119) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (7211470426241615548119) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7211470426241615548119) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (8589934592000000000000) + (901433803407872441707) * (1)) * (8589934592000000000000) = (901433803407872441707) * (1) * (8589934592000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (901433803407872441707) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (901433803407872441707) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7211470426241615548119) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (901433803407872441707) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((7211470426241615548119 : Int) * (109951162777600000000000) + (17460057534582379264881) * (68719476736000000000000)) * (549755813888000000000000) = (144992051082844820709357) * (68719476736000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (7211470426241615548119) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (17460057534582379264881) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (144992051082844820709357) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((901433803407872441707 : Int) * (164926744166400000000000) + (26190086302623459374503) * (8589934592000000000000)) * (824633720832000000000000) = (217488076640273051276387) * (8589934592000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (901433803407872441707) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (26190086302623459374503) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (217488076640273051276387) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F02.g q11EdgeS005G029082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (144992051082844820709357) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (217488076640273051276387) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((144992051082844820709357 : Int) * (54975581388800000000000) + (273763992847006194973) * (549755813888000000000000)) * (549755813888000000000000) = (147729691011314882659087) * (549755813888000000000000) * (54975581388800000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (144992051082844820709357) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (273763992847006194973) (54975581388800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (147729691011314882659087) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((217488076640273051276387 : Int) * (274877906944000000000000) + (1368819964252864403577) * (824633720832000000000000)) * (412316860416000000000000) = (110797268266515822243559) * (824633720832000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (217488076640273051276387) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1368819964252864403577) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (110797268266515822243559) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F02.g q11EdgeS005G029082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F03.g q11EdgeS005G029082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (147729691011314882659087) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (110797268266515822243559) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((147729691011314882659087 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (147729691011314882659087) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (147729691011314882659087) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (147729691011314882659087) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((110797268266515822243559 : Int) * (1) + (0) * (412316860416000000000000)) * (412316860416000000000000) = (110797268266515822243559) * (412316860416000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (110797268266515822243559) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (110797268266515822243559) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F02.g q11EdgeS005G029082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F03.g q11EdgeS005G029082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F04.g q11EdgeS005G029082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (147729691011314882659087) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (110797268266515822243559) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (96856443452724200079360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (64570962301816133386240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-63432704302059967008445932855634570317809613629 : Int) * (412316860416000000000000) - (110797268266515822243559) * (96856443452724200079360000000000000000000000000)) * (64570962301816133386240000000000000000000000000) = (-59639897330221017200045437676768595523966174711) * (96856443452724200079360000000000000000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-63432704302059967008445932855634570317809613629) (96856443452724200079360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (110797268266515822243559) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-59639897330221017200045437676768595523966174711) (64570962301816133386240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (6053527715795262504960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (774851547621793600634880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-3964544014603652831257659637783275877611985961 : Int) * (549755813888000000000000) - (147729691011314882659087) * (6053527715795262504960000000000000000000000000)) * (774851547621793600634880000000000000000000000000) = (-715678767400350194630499771141128404899031468633) * (6053527715795262504960000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-3964544014603652831257659637783275877611985961) (6053527715795262504960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (147729691011314882659087) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-715678767400350194630499771141128404899031468633) (774851547621793600634880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082E0.g q11EdgeS005G029082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G029082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F00.g q11EdgeS005G029082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P07.g q11EdgeS005G029082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F02.g q11EdgeS005G029082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F03.g q11EdgeS005G029082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F04.g q11EdgeS005G029082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-59639897330221017200045437676768595523966174711) (64570962301816133386240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-715678767400350194630499771141128404899031468633) (774851547621793600634880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-331812795829) * (51539607552000000000000)) * (51539607552000000000000) = (20015738374909833314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-331812795829) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20015738374909833314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-331812795909) * (103079215104000000000000)) * (103079215104000000000000) = (40031476757404219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-331812795909) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (40031476757404219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G029082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20015738374909833314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (40031476757404219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20015738374909833314171)) * (25769803776000000000000) = (20015738374909833314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20015738374909833314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20015738374909833314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (40031476757404219454039)) * (51539607552000000000000) = (40031476757404219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (40031476757404219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (40031476757404219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G029082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20015738374909833314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (40031476757404219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (64570962301816133386240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (193712886905448400158720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-59639897330221017200045437676768595523966174711 : Int) * (51539607552000000000000) - (40031476757404219454039) * (64570962301816133386240000000000000000000000000)) * (193712886905448400158720000000000000000000000000) = (-329378985300982625781318345469652906405882899133) * (64570962301816133386240000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-59639897330221017200045437676768595523966174711) (64570962301816133386240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (40031476757404219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-329378985300982625781318345469652906405882899133) (193712886905448400158720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (774851547621793600634880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (774851547621793600634880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-715678767400350194630499771141128404899031468633 : Int) * (25769803776000000000000) - (20015738374909833314171) * (774851547621793600634880000000000000000000000000)) * (774851547621793600634880000000000000000000000000) = (-1317515940527601575471532655683418218883406468633) * (774851547621793600634880000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-715678767400350194630499771141128404899031468633) (774851547621793600634880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20015738374909833314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1317515940527601575471532655683418218883406468633) (774851547621793600634880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082E0.g q11EdgeS005G029082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G029082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F00.g q11EdgeS005G029082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P07.g q11EdgeS005G029082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F02.g q11EdgeS005G029082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F03.g q11EdgeS005G029082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F04.g q11EdgeS005G029082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G029082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-329378985300982625781318345469652906405882899133) (193712886905448400158720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1317515940527601575471532655683418218883406468633) (774851547621793600634880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G029082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-329378985300982625781318345469652906405882899133) (193712886905448400158720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1317515940527601575471532655683418218883406468633) (774851547621793600634880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G029082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082E0.g q11EdgeS005G029082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G029082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F00.g q11EdgeS005G029082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P07.g q11EdgeS005G029082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F02.g q11EdgeS005G029082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F03.g q11EdgeS005G029082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F04.g q11EdgeS005G029082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G029082FS48.v))) q11EdgeS005G029082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082E0.g q11EdgeS005G029082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G029082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F00.g q11EdgeS005G029082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P00.g q11EdgeS005G029082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P01.g q11EdgeS005G029082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P02.g q11EdgeS005G029082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P03.g q11EdgeS005G029082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P04.g q11EdgeS005G029082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P05.g q11EdgeS005G029082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P06.g q11EdgeS005G029082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082P07.g q11EdgeS005G029082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F01.g q11EdgeS005G029082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F02.g q11EdgeS005G029082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F03.g q11EdgeS005G029082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G029082F04.g q11EdgeS005G029082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G029082FS48.v))) = q11EdgeS005G029082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G029082DCore_exact : q11DIcore q11EdgeS005G029082Xp q11EdgeS005G029082Yp q11EdgeS005G029082PE q11EdgeS005G029082FE q11EdgeS005G029082E0 q11EdgeS005G029082E2 q11LiteralS005G029082FS48 = q11EdgeS005G029082D := by
  refine q11DICore082_exact q11EdgeS005G029082Xp q11EdgeS005G029082Yp q11EdgeS005G029082PE q11EdgeS005G029082FE q11EdgeS005G029082E0 q11EdgeS005G029082E2 q11LiteralS005G029082FS48 q11EdgeGlobals082L11 q11EdgeS005G029082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G029082Xp = N3.frac (-242497562211000) (384872927080489) := by simp only [q11EdgeS005G029082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G029082Yp = N3.frac (-76685900301431981) (76974585416097800) := by simp only [q11EdgeS005G029082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G029082FS48.c0 = N3.frac (11503997035065757076841585762294078244737456795245311687085971916596339535224893842441094619244609393943968375089147619731414093575984277537649947446253960934583336749196255983131273821039790468734302271176399555353460527857414460393191855199425422619653924381434442307586001042691755866272868350514189989733838204241636628465507405248139553056671118221741973985801214979949054534594081946229646305469087474568806991473368272519597301276842021014444486720957479388410807321829623971354550173741205654989604280076958273426231940672503787692546794360350249075808884125112218421961559680799189595732274096158675465875812644309539121475657705029481028253532672831635371940135239267883747135054556973265281) (12451836660102007824981545947268270725170402716243448355324323139547107115192361897412257950847335200242858365278120435466155163064803070864323171509944537266972707846865139454018213108023464768814806374684784711828089671940206231523467597354389293097483154869218941023999377665799387483713635406530082683742627783979508464213434204099566827430266918068143683689001310110506726813407810785237872001130009662135532274066514575939282974232163957078810090192086593345189943136298524774238040665644221077470534068762349688614293966560047862977886649856809452052284846570057144029594028934638683999702987990113700853689950572574023134455566656069686856009925703041744243234615839516234202955854556973265281) := by simp only [q11LiteralS005G029082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G029082FS48.c1 = N3.frac (-4756333933526205180448489513753855358178223571243086451532002349464245410394002860681836915699406696449661889559847391300086033234131385554989909589456676995343217643735998833900593816253992929921871742257228683762117295269162597808480513351942676062094587072487447224389685939824070372333506422587389800447217933970118153125184868286717391423166631290877010811766099089762448278042988510258689816365254987837727720181523524991597343349851413964753407833467260569180169735350960047338790998261635778207824309587266618586652819652828389109308102888967901962402423705592418624484411385673024273477509950292589362424190077963805859680848997154402737080693579582829213879384526396093900694614405249805662832168636202409) (4792374822901599751112501817535066659974421309567606957314727195683024014985617596095047459982451258873351172823372808019244382775148411482063413263753871417264292358220220277817499799709230025106833506140326744698132029528428050914871902752533646975346677959833917688015581072495323964606558587898694636280240295023477498347825831629790789958960751521190398966334908885509443851350222916061049470619265205703336724718572514737255304276775467017796653830678704767692832597591766508740540866285165361858215913602310608715134657035281649358845863647841503252953761923400158595507758003595075793313889154853000910698311695364540639559539038434336800826360671735591819991233498268886316015953969890302646882168636202409) := by simp only [q11LiteralS005G029082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G029082FS48.s0 = N3.frac (4765111586002849890701225777381625964261329970619763938882597168681822866494536087871353203980579528109992891996241135047949062236165292610235877829587830777071912290355008320536257136544797926194076041890521786402874685308318750697583774831824354005747594236862285172664487575708621467422361362989369881833872072288568382169490337786856763888499451904893520281359557908955912980472208670060539748007413664879357990212835890340294215026267731259204239216329252232093571502063172704046980464175708350462712182309391864186718211557206527615375243383992594208821215734821271377345278232901168584472524333540442381629956155647701175069749482165340678483894058588833846991129724371621138024937203360000000) (12451836660102007824981545947268270725170402716243448355324323139547107115192361897412257950847335200242858365278120435466155163064803070864323171509944537266972707846865139454018213108023464768814806374684784711828089671940206231523467597354389293097483154869218941023999377665799387483713635406530082683742627783979508464213434204099566827430266918068143683689001310110506726813407810785237872001130009662135532274066514575939282974232163957078810090192086593345189943136298524774238040665644221077470534068762349688614293966560047862977886649856809452052284846570057144029594028934638683999702987990113700853689950572574023134455566656069686856009925703041744243234615839516234202955854556973265281) := by simp only [q11LiteralS005G029082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G029082FS48.s1 = N3.frac (586637840552649636240249463521766670987672719384382012410378332194185101719902254870668225496163341673284639804138976285809361597236644456524122574774021347822170940925828058385754268338222999223188574090473994131416277455243253099563502918972210221310471623223380008721513630726659310286086682917894765073772302601990902404832570408703175366017673608200364242838312221223406533453397169056355635866686415497680638864776579031245197371048380849978352221486086374225608601521629208333667560556381964174625426707269914434589516515934160386188078106927641626205125984604598639105541366219648274450687734503164334584257369373175218254073086349386497488481080106691677600826303770328979412569133521927423775397730000000) (4792374822901599751112501817535066659974421309567606957314727195683024014985617596095047459982451258873351172823372808019244382775148411482063413263753871417264292358220220277817499799709230025106833506140326744698132029528428050914871902752533646975346677959833917688015581072495323964606558587898694636280240295023477498347825831629790789958960751521190398966334908885509443851350222916061049470619265205703336724718572514737255304276775467017796653830678704767692832597591766508740540866285165361858215913602310608715134657035281649358845863647841503252953761923400158595507758003595075793313889154853000910698311695364540639559539038434336800826360671735591819991233498268886316015953969890302646882168636202409) := by simp only [q11LiteralS005G029082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G029082FS48.v.lo = N3.frac (-331812795909) (1099511627776) := by simp only [q11LiteralS005G029082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G029082FS48.v.hi = N3.frac (-331812795829) (1099511627776) := by simp only [q11LiteralS005G029082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G029082FS48.d.lo = N3.frac (79729130389) (1099511627776) := by simp only [q11LiteralS005G029082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G029082FS48.d.hi = N3.frac (9966141405) (137438953472) := by simp only [q11LiteralS005G029082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G029082P00.g.lo = N3.frac (17528939557) (137438953472) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G029082P00.g.hi = N3.frac (140231516465) (1099511627776) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G029082P00.l.lo = N3.frac (-541670868723) (1099511627776) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G029082P00.l.hi = N3.frac (-1083341737387) (2199023255552) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G029082P00.a.lo = N3.frac (-432380941625) (1099511627776) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G029082P00.a.hi = N3.frac (-432380941623) (1099511627776) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G029082PE.getD 0 dflt).g.lo = q11EdgeS005G029082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G029082PE.getD 0 dflt).g.lo = N3.frac (17528939557) (137438953472) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G029082PE.getD 0 dflt).g.hi = q11EdgeS005G029082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G029082PE.getD 0 dflt).g.hi = N3.frac (140231516465) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G029082PE.getD 0 dflt).l.lo = q11EdgeS005G029082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G029082PE.getD 0 dflt).l.lo = N3.frac (-541670868723) (1099511627776) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G029082PE.getD 0 dflt).l.hi = q11EdgeS005G029082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G029082PE.getD 0 dflt).l.hi = N3.frac (-1083341737387) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G029082PE.getD 0 dflt).a.lo = q11EdgeS005G029082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G029082PE.getD 0 dflt).a.lo = N3.frac (-432380941625) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G029082PE.getD 0 dflt).a.hi = q11EdgeS005G029082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G029082PE.getD 0 dflt).a.hi = N3.frac (-432380941623) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-242497562211000 : Int) * 1 < (0 : Int) * 384872927080489 := by decide +kernel
  have hBridge38 : q11EdgeS005G029082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-242497562211000 : Int) * (-1083341737387 : Int) * (105793064635295552940015616 : Int) = (32838466294722107135332125 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) = N3.frac (32838466294722107135332125) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-242497562211000 : Int) * (-541670868723 : Int) * (52896532317647776470007808 : Int) = (16419233148255263328319125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge48 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) = N3.frac (16419233148255263328319125) (52896532317647776470007808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (76974585416097800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-76685900301431981 : Int) * 1 < (0 : Int) * 76974585416097800 := by decide +kernel
  have hBridge52 : q11EdgeS005G029082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-76685900301431981 : Int) * (-432380941623 : Int) * (84634451708236442352012492800 : Int) = (33157521781540659480066245163 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi) = N3.frac (33157521781540659480066245163) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (3385378068329457694080499712 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-76685900301431981 : Int) * (-432380941625 : Int) * (3385378068329457694080499712 : Int) = (1326300871267761251226764365 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo) = N3.frac (1326300871267761251226764365) (3385378068329457694080499712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((32838466294722107135332125 : Int) * 84634451708236442352012492800 + (33157521781540659480066245163 : Int) * 105793064635295552940015616) * (84634451708236442352012492800 : Int) = (59428294817318345188331945163 : Int) * 105793064635295552940015616 * 84634451708236442352012492800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) = N3.frac (59428294817318345188331945163) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (3385378068329457694080499712 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3385378068329457694080499712 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((16419233148255263328319125 : Int) * 3385378068329457694080499712 + (1326300871267761251226764365 : Int) * 52896532317647776470007808) * (3385378068329457694080499712 : Int) = (2377131792756098104239188365 : Int) * 52896532317647776470007808 * 3385378068329457694080499712 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) = N3.frac (2377131792756098104239188365) (3385378068329457694080499712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G029082P01.g.lo = N3.frac (201965367967) (1099511627776) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G029082P01.g.hi = N3.frac (100982683985) (549755813888) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G029082P01.l.lo = N3.frac (-884124239419) (2199023255552) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G029082P01.l.hi = N3.frac (-884124239417) (2199023255552) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G029082P01.a.lo = N3.frac (-311554815777) (549755813888) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G029082P01.a.hi = N3.frac (-9736087993) (17179869184) := by simp only [q11EdgeS005G029082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G029082PE.getD 1 dflt).g.lo = q11EdgeS005G029082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G029082PE.getD 1 dflt).g.lo = N3.frac (201965367967) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G029082PE.getD 1 dflt).g.hi = q11EdgeS005G029082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G029082PE.getD 1 dflt).g.hi = N3.frac (100982683985) (549755813888) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G029082PE.getD 1 dflt).l.lo = q11EdgeS005G029082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G029082PE.getD 1 dflt).l.lo = N3.frac (-884124239419) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G029082PE.getD 1 dflt).l.hi = q11EdgeS005G029082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G029082PE.getD 1 dflt).l.hi = N3.frac (-884124239417) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G029082PE.getD 1 dflt).a.lo = q11EdgeS005G029082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G029082PE.getD 1 dflt).a.lo = N3.frac (-311554815777) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G029082PE.getD 1 dflt).a.hi = q11EdgeS005G029082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G029082PE.getD 1 dflt).a.hi = N3.frac (-9736087993) (17179869184) := hBridge89.trans hBridge78
  have hInt91 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-242497562211000 : Int) * (-884124239417 : Int) * (105793064635295552940015616 : Int) = (26799746593784626983873375 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) = N3.frac (26799746593784626983873375) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-242497562211000 : Int) * (-884124239419 : Int) * (105793064635295552940015616 : Int) = (26799746593845251374426125 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) = N3.frac (26799746593845251374426125) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1322413307941194411750195200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-76685900301431981 : Int) * (-9736087993 : Int) * (1322413307941194411750195200 : Int) = (746620673157166990920304133 : Int) * 76974585416097800 * 17179869184 := by decide +kernel
  have hBridge105 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi) = N3.frac (746620673157166990920304133) (1322413307941194411750195200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-76685900301431981 : Int) * (-311554815777 : Int) * (42317225854118221176006246400 : Int) = (23891861541106029609751164237 : Int) * 76974585416097800 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo) = N3.frac (23891861541106029609751164237) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1322413307941194411750195200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (2644826615882388823500390400 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((26799746593784626983873375 : Int) * 1322413307941194411750195200 + (746620673157166990920304133 : Int) * 105793064635295552940015616) * (2644826615882388823500390400 : Int) = (2163235011158949656437442641 : Int) * 105793064635295552940015616 * 1322413307941194411750195200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) = N3.frac (2163235011158949656437442641) (2644826615882388823500390400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((26799746593845251374426125 : Int) * 42317225854118221176006246400 + (23891861541106029609751164237 : Int) * 105793064635295552940015616) * (42317225854118221176006246400 : Int) = (34611760178644130159521614237 : Int) * 105793064635295552940015616 * 42317225854118221176006246400 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) = N3.frac (34611760178644130159521614237) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G029082P02.g.lo = N3.frac (15628689119) (68719476736) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G029082P02.g.hi = N3.frac (250059025907) (1099511627776) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G029082P02.l.lo = N3.frac (-162888766349) (549755813888) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G029082P02.l.hi = N3.frac (-651555065395) (2199023255552) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G029082P02.a.lo = N3.frac (-779578248093) (1099511627776) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G029082P02.a.hi = N3.frac (-779578248091) (1099511627776) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G029082PE.getD 2 dflt).g.lo = q11EdgeS005G029082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G029082PE.getD 2 dflt).g.lo = N3.frac (15628689119) (68719476736) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G029082PE.getD 2 dflt).g.hi = q11EdgeS005G029082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G029082PE.getD 2 dflt).g.hi = N3.frac (250059025907) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G029082PE.getD 2 dflt).l.lo = q11EdgeS005G029082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G029082PE.getD 2 dflt).l.lo = N3.frac (-162888766349) (549755813888) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G029082PE.getD 2 dflt).l.hi = q11EdgeS005G029082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G029082PE.getD 2 dflt).l.hi = N3.frac (-651555065395) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G029082PE.getD 2 dflt).a.lo = q11EdgeS005G029082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G029082PE.getD 2 dflt).a.lo = N3.frac (-779578248093) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G029082PE.getD 2 dflt).a.hi = q11EdgeS005G029082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G029082PE.getD 2 dflt).a.hi = N3.frac (-779578248091) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-242497562211000 : Int) * (-651555065395 : Int) * (105793064635295552940015616 : Int) = (19750064375564523223543125 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) = N3.frac (19750064375564523223543125) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-242497562211000 : Int) * (-162888766349 : Int) * (26448266158823888235003904 : Int) = (4937516093898708854704875 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge148 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) = N3.frac (4937516093898708854704875) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-76685900301431981 : Int) * (-779578248091 : Int) * (84634451708236442352012492800 : Int) = (59782659810271432566579598271 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi) = N3.frac (59782659810271432566579598271) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-76685900301431981 : Int) * (-779578248093 : Int) * (84634451708236442352012492800 : Int) = (59782659810424804367182462233 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo) = N3.frac (59782659810424804367182462233) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((19750064375564523223543125 : Int) * 84634451708236442352012492800 + (59782659810271432566579598271 : Int) * 105793064635295552940015616) * (84634451708236442352012492800 : Int) = (75582711310723051145414098271 : Int) * 105793064635295552940015616 * 84634451708236442352012492800 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) = N3.frac (75582711310723051145414098271) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((4937516093898708854704875 : Int) * 84634451708236442352012492800 + (59782659810424804367182462233 : Int) * 26448266158823888235003904) * (84634451708236442352012492800 : Int) = (75582711310900672702238062233 : Int) * 26448266158823888235003904 * 84634451708236442352012492800 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) = N3.frac (75582711310900672702238062233) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G029082P03.g.lo = N3.frac (283202352219) (1099511627776) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G029082P03.g.hi = N3.frac (283202352599) (1099511627776) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G029082P03.l.lo = N3.frac (-204350069811) (1099511627776) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G029082P03.l.hi = N3.frac (-408700138381) (2199023255552) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G029082P03.a.lo = N3.frac (-226368877771) (274877906944) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G029082P03.a.hi = N3.frac (-452737755541) (549755813888) := by simp only [q11EdgeS005G029082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G029082PE.getD 3 dflt).g.lo = q11EdgeS005G029082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G029082PE.getD 3 dflt).g.lo = N3.frac (283202352219) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G029082PE.getD 3 dflt).g.hi = q11EdgeS005G029082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G029082PE.getD 3 dflt).g.hi = N3.frac (283202352599) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G029082PE.getD 3 dflt).l.lo = q11EdgeS005G029082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G029082PE.getD 3 dflt).l.lo = N3.frac (-204350069811) (1099511627776) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G029082PE.getD 3 dflt).l.hi = q11EdgeS005G029082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G029082PE.getD 3 dflt).l.hi = N3.frac (-408700138381) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G029082PE.getD 3 dflt).a.lo = q11EdgeS005G029082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G029082PE.getD 3 dflt).a.lo = N3.frac (-226368877771) (274877906944) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G029082PE.getD 3 dflt).a.hi = q11EdgeS005G029082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G029082PE.getD 3 dflt).a.hi = N3.frac (-452737755541) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-242497562211000 : Int) * (-408700138381 : Int) * (105793064635295552940015616 : Int) = (12388598404086357040048875 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) = N3.frac (12388598404086357040048875) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-242497562211000 : Int) * (-204350069811 : Int) * (52896532317647776470007808 : Int) = (6194299220851895689015125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge196 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) = N3.frac (6194299220851895689015125) (52896532317647776470007808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-76685900301431981 : Int) * (-452737755541 : Int) * (42317225854118221176006246400 : Int) = (34718602384111210426217356721 : Int) * 76974585416097800 * 549755813888 := by decide +kernel
  have hBridge201 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi) = N3.frac (34718602384111210426217356721) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-76685900301431981 : Int) * (-226368877771 : Int) * (21158612927059110588003123200 : Int) = (17359301192093948163259394351 : Int) * 76974585416097800 * 274877906944 := by decide +kernel
  have hBridge206 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo) = N3.frac (17359301192093948163259394351) (21158612927059110588003123200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((12388598404086357040048875 : Int) * 42317225854118221176006246400 + (34718602384111210426217356721 : Int) * 105793064635295552940015616) * (42317225854118221176006246400 : Int) = (39674041745745753242236906721 : Int) * 105793064635295552940015616 * 42317225854118221176006246400 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) = N3.frac (39674041745745753242236906721) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((6194299220851895689015125 : Int) * 21158612927059110588003123200 + (17359301192093948163259394351 : Int) * 52896532317647776470007808) * (21158612927059110588003123200 : Int) = (19837020880434706438865444351 : Int) * 52896532317647776470007808 * 21158612927059110588003123200 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) = N3.frac (19837020880434706438865444351) (21158612927059110588003123200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G029082P04.g.lo = N3.frac (150609317425) (549755813888) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G029082P04.g.hi = N3.frac (150609317427) (549755813888) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G029082P04.l.lo = N3.frac (-10567587249) (137438953472) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G029082P04.l.hi = N3.frac (-169081395981) (2199023255552) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G029082P04.a.lo = N3.frac (-1006491990923) (1099511627776) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G029082P04.a.hi = N3.frac (-1006491990921) (1099511627776) := by simp only [q11EdgeS005G029082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G029082PE.getD 4 dflt).g.lo = q11EdgeS005G029082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G029082PE.getD 4 dflt).g.lo = N3.frac (150609317425) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G029082PE.getD 4 dflt).g.hi = q11EdgeS005G029082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G029082PE.getD 4 dflt).g.hi = N3.frac (150609317427) (549755813888) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G029082PE.getD 4 dflt).l.lo = q11EdgeS005G029082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G029082PE.getD 4 dflt).l.lo = N3.frac (-10567587249) (137438953472) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G029082PE.getD 4 dflt).l.hi = q11EdgeS005G029082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G029082PE.getD 4 dflt).l.hi = N3.frac (-169081395981) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G029082PE.getD 4 dflt).a.lo = q11EdgeS005G029082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G029082PE.getD 4 dflt).a.lo = N3.frac (-1006491990923) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G029082PE.getD 4 dflt).a.hi = q11EdgeS005G029082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G029082PE.getD 4 dflt).a.hi = N3.frac (-1006491990921) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-242497562211000 : Int) * (-169081395981 : Int) * (105793064635295552940015616 : Int) = (5125228292578159109248875 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) = N3.frac (5125228292578159109248875) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (6612066539705972058750976 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-242497562211000 : Int) * (-10567587249 : Int) * (6612066539705972058750976 : Int) = (320326768291818480942375 : Int) * 384872927080489 * 137438953472 := by decide +kernel
  have hBridge244 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) = N3.frac (320326768291818480942375) (6612066539705972058750976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-76685900301431981 : Int) * (-1006491990921 : Int) * (84634451708236442352012492800 : Int) = (77183744469957588583951044501 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi) = N3.frac (77183744469957588583951044501) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-76685900301431981 : Int) * (-1006491990923 : Int) * (84634451708236442352012492800 : Int) = (77183744470110960384553908463 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo) = N3.frac (77183744470110960384553908463) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((5125228292578159109248875 : Int) * 84634451708236442352012492800 + (77183744469957588583951044501 : Int) * 105793064635295552940015616) * (84634451708236442352012492800 : Int) = (81283927104020115871350144501 : Int) * 105793064635295552940015616 * 84634451708236442352012492800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) = N3.frac (81283927104020115871350144501) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (6612066539705972058750976 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((320326768291818480942375 : Int) * 84634451708236442352012492800 + (77183744470110960384553908463 : Int) * 6612066539705972058750976) * (84634451708236442352012492800 : Int) = (81283927104246236940616308463 : Int) * 6612066539705972058750976 * 84634451708236442352012492800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) = N3.frac (81283927104246236940616308463) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G029082P05.g.lo = N3.frac (152274078417) (549755813888) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G029082P05.g.hi = N3.frac (304548156837) (1099511627776) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G029082P05.l.lo = N3.frac (60555608147) (2199023255552) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G029082P05.l.hi = N3.frac (60555608149) (2199023255552) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G029082P05.a.lo = N3.frac (-1088057053597) (1099511627776) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G029082P05.a.hi = N3.frac (-1088057053595) (1099511627776) := by simp only [q11EdgeS005G029082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G029082PE.getD 5 dflt).g.lo = q11EdgeS005G029082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G029082PE.getD 5 dflt).g.lo = N3.frac (152274078417) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G029082PE.getD 5 dflt).g.hi = q11EdgeS005G029082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G029082PE.getD 5 dflt).g.hi = N3.frac (304548156837) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G029082PE.getD 5 dflt).l.lo = q11EdgeS005G029082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G029082PE.getD 5 dflt).l.lo = N3.frac (60555608147) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G029082PE.getD 5 dflt).l.hi = q11EdgeS005G029082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G029082PE.getD 5 dflt).l.hi = N3.frac (60555608149) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G029082PE.getD 5 dflt).a.lo = q11EdgeS005G029082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G029082PE.getD 5 dflt).a.lo = N3.frac (-1088057053597) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G029082PE.getD 5 dflt).a.hi = q11EdgeS005G029082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G029082PE.getD 5 dflt).a.hi = N3.frac (-1088057053595) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-242497562211000 : Int) * (60555608149 : Int) * (105793064635295552940015616 : Int) = (-1835573419292133257179875 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) = N3.frac (-1835573419292133257179875) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-242497562211000 : Int) * (60555608147 : Int) * (105793064635295552940015616 : Int) = (-1835573419231508866627125 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) = N3.frac (-1835573419231508866627125) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (16926890341647288470402498560 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-76685900301431981 : Int) * (-1088057053595 : Int) * (16926890341647288470402498560 : Int) = (16687726946851200721232804339 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi) = N3.frac (16687726946851200721232804339) (16926890341647288470402498560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-76685900301431981 : Int) * (-1088057053597 : Int) * (84634451708236442352012492800 : Int) = (83438634734409375406766885657 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo) = N3.frac (83438634734409375406766885657) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (16926890341647288470402498560 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (16926890341647288470402498560 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-1835573419292133257179875 : Int) * 16926890341647288470402498560 + (16687726946851200721232804339 : Int) * 105793064635295552940015616) * (16926890341647288470402498560 : Int) = (16394035199764459400084024339 : Int) * 105793064635295552940015616 * 16926890341647288470402498560 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) = N3.frac (16394035199764459400084024339) (16926890341647288470402498560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-1835573419231508866627125 : Int) * 84634451708236442352012492800 + (83438634734409375406766885657 : Int) * 105793064635295552940015616) * (84634451708236442352012492800 : Int) = (81970175999024168313465185657 : Int) * 105793064635295552940015616 * 84634451708236442352012492800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) = N3.frac (81970175999024168313465185657) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G029082P06.g.lo = N3.frac (73479034417) (274877906944) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G029082P06.g.hi = N3.frac (293916137675) (1099511627776) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G029082P06.l.lo = N3.frac (277445945127) (2199023255552) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G029082P06.l.hi = N3.frac (277445945137) (2199023255552) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G029082P06.a.lo = N3.frac (-577306313787) (549755813888) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G029082P06.a.hi = N3.frac (-288653156893) (274877906944) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G029082PE.getD 6 dflt).g.lo = q11EdgeS005G029082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G029082PE.getD 6 dflt).g.lo = N3.frac (73479034417) (274877906944) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G029082PE.getD 6 dflt).g.hi = q11EdgeS005G029082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G029082PE.getD 6 dflt).g.hi = N3.frac (293916137675) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G029082PE.getD 6 dflt).l.lo = q11EdgeS005G029082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G029082PE.getD 6 dflt).l.lo = N3.frac (277445945127) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G029082PE.getD 6 dflt).l.hi = q11EdgeS005G029082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G029082PE.getD 6 dflt).l.hi = N3.frac (277445945137) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G029082PE.getD 6 dflt).a.lo = q11EdgeS005G029082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G029082PE.getD 6 dflt).a.lo = N3.frac (-577306313787) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G029082PE.getD 6 dflt).a.hi = q11EdgeS005G029082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G029082PE.getD 6 dflt).a.hi = N3.frac (-288653156893) (274877906944) := hBridge329.trans hBridge318
  have hInt331 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-242497562211000 : Int) * (277445945137 : Int) * (105793064635295552940015616 : Int) = (-8409995667631168802238375 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) = N3.frac (-8409995667631168802238375) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-242497562211000 : Int) * (277445945127 : Int) * (105793064635295552940015616 : Int) = (-8409995667328046849474625 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) = N3.frac (-8409995667328046849474625) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-76685900301431981 : Int) * (-288653156893 : Int) * (21158612927059110588003123200 : Int) = (22135627211190201604160795033 : Int) * 76974585416097800 * 274877906944 := by decide +kernel
  have hBridge345 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi) = N3.frac (22135627211190201604160795033) (21158612927059110588003123200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-76685900301431981 : Int) * (-577306313787 : Int) * (42317225854118221176006246400 : Int) = (44271254422457089108623022047 : Int) * 76974585416097800 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo) = N3.frac (44271254422457089108623022047) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-8409995667631168802238375 : Int) * 21158612927059110588003123200 + (22135627211190201604160795033 : Int) * 105793064635295552940015616) * (21158612927059110588003123200 : Int) = (20453628077663967843713120033 : Int) * 105793064635295552940015616 * 21158612927059110588003123200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) = N3.frac (20453628077663967843713120033) (21158612927059110588003123200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-8409995667328046849474625 : Int) * 42317225854118221176006246400 + (44271254422457089108623022047 : Int) * 105793064635295552940015616) * (42317225854118221176006246400 : Int) = (40907256155525870368833172047 : Int) * 105793064635295552940015616 * 42317225854118221176006246400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) = N3.frac (40907256155525870368833172047) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G029082P07.g.lo = N3.frac (33768413483) (137438953472) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G029082P07.g.hi = N3.frac (135073653937) (549755813888) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G029082P07.l.lo = N3.frac (240466934605) (1099511627776) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G029082P07.l.hi = N3.frac (480933869223) (2199023255552) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G029082P07.a.lo = N3.frac (-1209576558081) (1099511627776) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G029082P07.a.hi = N3.frac (-1209576558079) (1099511627776) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G029082PE.getD 7 dflt).g.lo = q11EdgeS005G029082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G029082PE.getD 7 dflt).g.lo = N3.frac (33768413483) (137438953472) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G029082PE.getD 7 dflt).g.hi = q11EdgeS005G029082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G029082PE.getD 7 dflt).g.hi = N3.frac (135073653937) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G029082PE.getD 7 dflt).l.lo = q11EdgeS005G029082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G029082PE.getD 7 dflt).l.lo = N3.frac (240466934605) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G029082PE.getD 7 dflt).l.hi = q11EdgeS005G029082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G029082PE.getD 7 dflt).l.hi = N3.frac (480933869223) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G029082PE.getD 7 dflt).a.lo = q11EdgeS005G029082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G029082PE.getD 7 dflt).a.lo = N3.frac (-1209576558081) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G029082PE.getD 7 dflt).a.hi = q11EdgeS005G029082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G029082PE.getD 7 dflt).a.hi = N3.frac (-1209576558079) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-242497562211000 : Int) * (480933869223 : Int) * (105793064635295552940015616 : Int) = (-14578161358910172591506625 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) = N3.frac (-14578161358910172591506625) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-242497562211000 : Int) * (240466934605 : Int) * (52896532317647776470007808 : Int) = (-7289080679258057026456875 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) = N3.frac (-7289080679258057026456875) (52896532317647776470007808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-76685900301431981 : Int) * (-1209576558079 : Int) * (84634451708236442352012492800 : Int) = (92757467339795444172914524499 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi) = N3.frac (92757467339795444172914524499) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-76685900301431981 : Int) * (-1209576558081 : Int) * (84634451708236442352012492800 : Int) = (92757467339948815973517388461 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo) = N3.frac (92757467339948815973517388461) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-14578161358910172591506625 : Int) * 84634451708236442352012492800 + (92757467339795444172914524499 : Int) * 105793064635295552940015616) * (84634451708236442352012492800 : Int) = (81094938252667306099709224499 : Int) * 105793064635295552940015616 * 84634451708236442352012492800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)) = N3.frac (81094938252667306099709224499) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-7289080679258057026456875 : Int) * 84634451708236442352012492800 + (92757467339948815973517388461 : Int) * 52896532317647776470007808) * (84634451708236442352012492800 : Int) = (81094938253135924731186388461 : Int) * 52896532317647776470007808 * 84634451708236442352012492800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)) = N3.frac (81094938253135924731186388461) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G029082P08.g.lo = N3.frac (234071060319) (1099511627776) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G029082P08.g.hi = N3.frac (117035530161) (549755813888) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G029082P08.l.lo = N3.frac (671396443801) (2199023255552) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G029082P08.l.hi = N3.frac (671396443803) (2199023255552) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G029082P08.a.lo = N3.frac (-1255519659513) (1099511627776) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G029082P08.a.hi = N3.frac (-1255519659511) (1099511627776) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G029082PE.getD 8 dflt).g.lo = q11EdgeS005G029082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G029082PE.getD 8 dflt).g.lo = N3.frac (234071060319) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G029082PE.getD 8 dflt).g.hi = q11EdgeS005G029082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G029082PE.getD 8 dflt).g.hi = N3.frac (117035530161) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G029082PE.getD 8 dflt).l.lo = q11EdgeS005G029082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G029082PE.getD 8 dflt).l.lo = N3.frac (671396443801) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G029082PE.getD 8 dflt).l.hi = q11EdgeS005G029082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G029082PE.getD 8 dflt).l.hi = N3.frac (671396443803) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G029082PE.getD 8 dflt).a.lo = q11EdgeS005G029082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G029082PE.getD 8 dflt).a.lo = N3.frac (-1255519659513) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G029082PE.getD 8 dflt).a.hi = q11EdgeS005G029082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G029082PE.getD 8 dflt).a.hi = N3.frac (-1255519659511) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-242497562211000 : Int) * (671396443803 : Int) * (105793064635295552940015616 : Int) = (-20351500112420269741054125 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) = N3.frac (-20351500112420269741054125) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-242497562211000 : Int) * (671396443801 : Int) * (105793064635295552940015616 : Int) = (-20351500112359645350501375 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) = N3.frac (-20351500112359645350501375) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-76685900301431981 : Int) * (-1255519659511 : Int) * (84634451708236442352012492800 : Int) = (96280655435748373050846221291 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi) = N3.frac (96280655435748373050846221291) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-76685900301431981 : Int) * (-1255519659513 : Int) * (84634451708236442352012492800 : Int) = (96280655435901744851449085253 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo) = N3.frac (96280655435901744851449085253) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-20351500112420269741054125 : Int) * 84634451708236442352012492800 + (96280655435748373050846221291 : Int) * 105793064635295552940015616) * (84634451708236442352012492800 : Int) = (79999455345812157258002921291 : Int) * 105793064635295552940015616 * 84634451708236442352012492800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi)) = N3.frac (79999455345812157258002921291) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-20351500112359645350501375 : Int) * 84634451708236442352012492800 + (96280655435901744851449085253 : Int) * 105793064635295552940015616) * (84634451708236442352012492800 : Int) = (79999455346014028571047985253 : Int) * 105793064635295552940015616 * 84634451708236442352012492800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo)) = N3.frac (79999455346014028571047985253) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G029082F00.g.lo = N3.frac (-259911521679) (1099511627776) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G029082F00.g.hi = N3.frac (-64977880419) (274877906944) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G029082F00.l.lo = N3.frac (-73773638619) (274877906944) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G029082F00.l.hi = N3.frac (-295094554475) (1099511627776) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G029082F00.a.lo = N3.frac (814221483507) (1099511627776) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G029082F00.a.hi = N3.frac (814221483509) (1099511627776) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G029082FE.getD 0 dflt).g.lo = q11EdgeS005G029082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G029082FE.getD 0 dflt).g.lo = N3.frac (-259911521679) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G029082FE.getD 0 dflt).g.hi = q11EdgeS005G029082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G029082FE.getD 0 dflt).g.hi = N3.frac (-64977880419) (274877906944) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G029082FE.getD 0 dflt).l.lo = q11EdgeS005G029082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G029082FE.getD 0 dflt).l.lo = N3.frac (-73773638619) (274877906944) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G029082FE.getD 0 dflt).l.hi = q11EdgeS005G029082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G029082FE.getD 0 dflt).l.hi = N3.frac (-295094554475) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G029082FE.getD 0 dflt).a.lo = q11EdgeS005G029082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G029082FE.getD 0 dflt).a.lo = N3.frac (814221483507) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G029082FE.getD 0 dflt).a.hi = q11EdgeS005G029082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G029082FE.getD 0 dflt).a.hi = N3.frac (814221483509) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-242497562211000 : Int) * (-295094554475 : Int) * (52896532317647776470007808 : Int) = (8944963760241080118028125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) = N3.frac (8944963760241080118028125) (52896532317647776470007808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-242497562211000 : Int) * (-73773638619 : Int) * (13224133079411944117501952 : Int) = (2236240940067848078326125 : Int) * 384872927080489 * 274877906944 := by decide +kernel
  have hBridge484 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) = N3.frac (2236240940067848078326125) (13224133079411944117501952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-76685900301431981 : Int) * (814221483509 : Int) * (84634451708236442352012492800 : Int) = (-62439307507655217846876701329 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi) = N3.frac (-62439307507655217846876701329) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-76685900301431981 : Int) * (814221483507 : Int) * (84634451708236442352012492800 : Int) = (-62439307507501846046273837367 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo) = N3.frac (-62439307507501846046273837367) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((8944963760241080118028125 : Int) * 84634451708236442352012492800 + (-62439307507655217846876701329 : Int) * 52896532317647776470007808) * (84634451708236442352012492800 : Int) = (-48127365491269489658031701329 : Int) * 52896532317647776470007808 * 84634451708236442352012492800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)) = N3.frac (-48127365491269489658031701329) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((2236240940067848078326125 : Int) * 84634451708236442352012492800 + (-62439307507501846046273837367 : Int) * 13224133079411944117501952) * (84634451708236442352012492800 : Int) = (-48127365491067618344986637367 : Int) * 13224133079411944117501952 * 84634451708236442352012492800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)) = N3.frac (-48127365491067618344986637367) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G029082F01.g.lo = N3.frac (-111638348649) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G029082F01.g.hi = N3.frac (-111638348631) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G029082F01.l.lo = N3.frac (528747818931) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G029082F01.l.hi = N3.frac (1057495637883) (2199023255552) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G029082F01.a.lo = N3.frac (1335234378749) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G029082F01.a.hi = N3.frac (1335234378751) (1099511627776) := by simp only [q11EdgeS005G029082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G029082FE.getD 1 dflt).g.lo = q11EdgeS005G029082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G029082FE.getD 1 dflt).g.lo = N3.frac (-111638348649) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G029082FE.getD 1 dflt).g.hi = q11EdgeS005G029082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G029082FE.getD 1 dflt).g.hi = N3.frac (-111638348631) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G029082FE.getD 1 dflt).l.lo = q11EdgeS005G029082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G029082FE.getD 1 dflt).l.lo = N3.frac (528747818931) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G029082FE.getD 1 dflt).l.hi = q11EdgeS005G029082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G029082FE.getD 1 dflt).l.hi = N3.frac (1057495637883) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G029082FE.getD 1 dflt).a.lo = q11EdgeS005G029082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G029082FE.getD 1 dflt).a.lo = N3.frac (1335234378749) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G029082FE.getD 1 dflt).a.hi = q11EdgeS005G029082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G029082FE.getD 1 dflt).a.hi = N3.frac (1335234378751) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-242497562211000 : Int) * (1057495637883 : Int) * (105793064635295552940015616 : Int) = (-32055014279424240104914125 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) = N3.frac (-32055014279424240104914125) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-242497562211000 : Int) * (528747818931 : Int) * (52896532317647776470007808 : Int) = (-16027507139393842002055125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge532 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) = N3.frac (-16027507139393842002055125) (52896532317647776470007808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-76685900301431981 : Int) * (1335234378751 : Int) * (84634451708236442352012492800 : Int) = (-102393650447943654786218235731 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi) = N3.frac (-102393650447943654786218235731) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-76685900301431981 : Int) * (1335234378749 : Int) * (84634451708236442352012492800 : Int) = (-102393650447790282985615371769 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo) = N3.frac (-102393650447790282985615371769) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-32055014279424240104914125 : Int) * 84634451708236442352012492800 + (-102393650447943654786218235731 : Int) * 105793064635295552940015616) * (84634451708236442352012492800 : Int) = (-128037661871483046870149535731 : Int) * 105793064635295552940015616 * 84634451708236442352012492800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) = N3.frac (-128037661871483046870149535731) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-16027507139393842002055125 : Int) * 84634451708236442352012492800 + (-102393650447790282985615371769 : Int) * 52896532317647776470007808) * (84634451708236442352012492800 : Int) = (-128037661870820430188903571769 : Int) * 52896532317647776470007808 * 84634451708236442352012492800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) = N3.frac (-128037661870820430188903571769) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G029082F02.g.lo = N3.frac (86455200159) (137438953472) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G029082F02.g.hi = N3.frac (691641601277) (1099511627776) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G029082F02.l.lo = N3.frac (2082839485667) (2199023255552) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G029082F02.l.hi = N3.frac (2082839485669) (2199023255552) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G029082F02.a.lo = N3.frac (742239518809) (549755813888) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G029082F02.a.hi = N3.frac (371119759405) (274877906944) := by simp only [q11EdgeS005G029082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G029082FE.getD 2 dflt).g.lo = q11EdgeS005G029082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G029082FE.getD 2 dflt).g.lo = N3.frac (86455200159) (137438953472) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G029082FE.getD 2 dflt).g.hi = q11EdgeS005G029082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G029082FE.getD 2 dflt).g.hi = N3.frac (691641601277) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G029082FE.getD 2 dflt).l.lo = q11EdgeS005G029082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G029082FE.getD 2 dflt).l.lo = N3.frac (2082839485667) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G029082FE.getD 2 dflt).l.hi = q11EdgeS005G029082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G029082FE.getD 2 dflt).l.hi = N3.frac (2082839485669) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G029082FE.getD 2 dflt).a.lo = q11EdgeS005G029082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G029082FE.getD 2 dflt).a.lo = N3.frac (742239518809) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G029082FE.getD 2 dflt).a.hi = q11EdgeS005G029082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G029082FE.getD 2 dflt).a.hi = N3.frac (371119759405) (274877906944) := hBridge569.trans hBridge558
  have hInt571 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-242497562211000 : Int) * (2082839485669 : Int) * (105793064635295552940015616 : Int) = (-63135437218943196306769875 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) = N3.frac (-63135437218943196306769875) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-242497562211000 : Int) * (2082839485667 : Int) * (105793064635295552940015616 : Int) = (-63135437218882571916217125 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) = N3.frac (-63135437218882571916217125) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (4231722585411822117600624640 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-76685900301431981 : Int) * (371119759405 : Int) * (4231722585411822117600624640 : Int) = (-5691930573924650753138506261 : Int) * 76974585416097800 * 274877906944 := by decide +kernel
  have hBridge585 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi) = N3.frac (-5691930573924650753138506261) (4231722585411822117600624640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-76685900301431981 : Int) * (742239518809 : Int) * (42317225854118221176006246400 : Int) = (-56919305739169821631083630629 : Int) * 76974585416097800 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo) = N3.frac (-56919305739169821631083630629) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (4231722585411822117600624640 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (4231722585411822117600624640 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-63135437218943196306769875 : Int) * 4231722585411822117600624640 + (-5691930573924650753138506261 : Int) * 105793064635295552940015616) * (4231722585411822117600624640 : Int) = (-8217348062682378605409301261 : Int) * 105793064635295552940015616 * 4231722585411822117600624640 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)) = N3.frac (-8217348062682378605409301261) (4231722585411822117600624640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-63135437218882571916217125 : Int) * 42317225854118221176006246400 + (-56919305739169821631083630629 : Int) * 105793064635295552940015616) * (42317225854118221176006246400 : Int) = (-82173480626722850397570480629 : Int) * 105793064635295552940015616 * 42317225854118221176006246400 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)) = N3.frac (-82173480626722850397570480629) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G029082F03.g.lo = N3.frac (1919735187847) (1099511627776) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G029082F03.g.hi = N3.frac (959867593929) (549755813888) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G029082F03.l.lo = N3.frac (2792774027575) (2199023255552) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G029082F03.l.hi = N3.frac (698193506895) (549755813888) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G029082F03.a.lo = N3.frac (97006730337) (68719476736) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G029082F03.a.hi = N3.frac (776053842697) (549755813888) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G029082FE.getD 3 dflt).g.lo = q11EdgeS005G029082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G029082FE.getD 3 dflt).g.lo = N3.frac (1919735187847) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G029082FE.getD 3 dflt).g.hi = q11EdgeS005G029082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G029082FE.getD 3 dflt).g.hi = N3.frac (959867593929) (549755813888) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G029082FE.getD 3 dflt).l.lo = q11EdgeS005G029082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G029082FE.getD 3 dflt).l.lo = N3.frac (2792774027575) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G029082FE.getD 3 dflt).l.hi = q11EdgeS005G029082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G029082FE.getD 3 dflt).l.hi = N3.frac (698193506895) (549755813888) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G029082FE.getD 3 dflt).a.lo = q11EdgeS005G029082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G029082FE.getD 3 dflt).a.lo = N3.frac (97006730337) (68719476736) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G029082FE.getD 3 dflt).a.hi = q11EdgeS005G029082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G029082FE.getD 3 dflt).a.hi = N3.frac (776053842697) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-242497562211000 : Int) * (698193506895 : Int) * (26448266158823888235003904 : Int) = (-21163777921698314993105625 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge623 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) = N3.frac (-21163777921698314993105625) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-242497562211000 : Int) * (2792774027575 : Int) * (105793064635295552940015616 : Int) = (-84655111686641698996040625 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) = N3.frac (-84655111686641698996040625) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-76685900301431981 : Int) * (776053842697 : Int) * (42317225854118221176006246400 : Int) = (-59512387609605319466819092757 : Int) * 76974585416097800 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi) = N3.frac (-59512387609605319466819092757) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-76685900301431981 : Int) * (97006730337 : Int) * (5289653231764777647000780800 : Int) = (-7439048451191079195814707597 : Int) * 76974585416097800 * 68719476736 := by decide +kernel
  have hBridge638 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo) = N3.frac (-7439048451191079195814707597) (5289653231764777647000780800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-21163777921698314993105625 : Int) * 42317225854118221176006246400 + (-59512387609605319466819092757 : Int) * 26448266158823888235003904) * (42317225854118221176006246400 : Int) = (-93374432284322623455788092757 : Int) * 26448266158823888235003904 * 42317225854118221176006246400 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)) = N3.frac (-93374432284322623455788092757) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-84655111686641698996040625 : Int) * 5289653231764777647000780800 + (-7439048451191079195814707597 : Int) * 105793064635295552940015616) * (5289653231764777647000780800 : Int) = (-11671804035523164145616738847 : Int) * 105793064635295552940015616 * 5289653231764777647000780800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)) = N3.frac (-11671804035523164145616738847) (5289653231764777647000780800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G029082F04.g.lo = N3.frac (216024889421) (68719476736) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G029082F04.g.hi = N3.frac (3456398230767) (1099511627776) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G029082F04.l.lo = N3.frac (3332281820129) (2199023255552) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G029082F04.l.hi = N3.frac (1666140910071) (1099511627776) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G029082F04.a.lo = N3.frac (1590406643657) (1099511627776) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G029082F04.a.hi = N3.frac (1590406643659) (1099511627776) := by simp only [q11EdgeS005G029082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G029082FE.getD 4 dflt).g.lo = q11EdgeS005G029082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G029082FE.getD 4 dflt).g.lo = N3.frac (216024889421) (68719476736) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G029082FE.getD 4 dflt).g.hi = q11EdgeS005G029082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G029082FE.getD 4 dflt).g.hi = N3.frac (3456398230767) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G029082FE.getD 4 dflt).l.lo = q11EdgeS005G029082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G029082FE.getD 4 dflt).l.lo = N3.frac (3332281820129) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G029082FE.getD 4 dflt).l.hi = q11EdgeS005G029082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G029082FE.getD 4 dflt).l.hi = N3.frac (1666140910071) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G029082FE.getD 4 dflt).a.lo = q11EdgeS005G029082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G029082FE.getD 4 dflt).a.lo = N3.frac (1590406643657) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G029082FE.getD 4 dflt).a.hi = q11EdgeS005G029082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G029082FE.getD 4 dflt).a.hi = N3.frac (1590406643659) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-242497562211000 : Int) * (1666140910071 : Int) * (52896532317647776470007808 : Int) = (-50504388624029309865872625 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.hi) = N3.frac (-50504388624029309865872625) (52896532317647776470007808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-242497562211000 : Int) * (3332281820129 : Int) * (105793064635295552940015616 : Int) = (-101008777247664561193152375 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.lo) = N3.frac (-101008777247664561193152375) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-76685900301431981 : Int) * (1590406643659 : Int) * (84634451708236442352012492800 : Int) = (-121961765314369133293693458479 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.hi) = N3.frac (-121961765314369133293693458479) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-76685900301431981 : Int) * (1590406643657 : Int) * (84634451708236442352012492800 : Int) = (-121961765314215761493090594517 : Int) * 76974585416097800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.lo) = N3.frac (-121961765314215761493090594517) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-50504388624029309865872625 : Int) * 84634451708236442352012492800 + (-121961765314369133293693458479 : Int) * 52896532317647776470007808) * (84634451708236442352012492800 : Int) = (-202768787112816029079089658479 : Int) * 52896532317647776470007808 * 84634451708236442352012492800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.hi)) = N3.frac (-202768787112816029079089658479) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-101008777247664561193152375 : Int) * 84634451708236442352012492800 + (-121961765314215761493090594517 : Int) * 105793064635295552940015616) * (84634451708236442352012492800 : Int) = (-202768787112347410447612494517 : Int) * 105793064635295552940015616 * 84634451708236442352012492800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.lo)) = N3.frac (-202768787112347410447612494517) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G029082E0.g.lo = N3.frac (-9978125919) (1099511627776) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G029082E0.g.hi = N3.frac (-9978125917) (1099511627776) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G029082E0.l.lo = N3.frac (-628539006719) (1099511627776) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G029082E0.l.hi = N3.frac (-1257078013431) (2199023255552) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G029082E0.a.lo = N3.frac (15452879495) (549755813888) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G029082E0.a.hi = N3.frac (1931609937) (68719476736) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-242497562211000 : Int) * (-1257078013431 : Int) * (105793064635295552940015616 : Int) = (38104794220758027006992625 : Int) * 384872927080489 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) = N3.frac (38104794220758027006992625) (105793064635295552940015616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-242497562211000 : Int) * (-628539006719 : Int) * (52896532317647776470007808 : Int) = (19052397110485106186963625 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge712 : (q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) = N3.frac (19052397110485106186963625) (52896532317647776470007808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-76685900301431981 : Int) * (1931609937 : Int) * (5289653231764777647000780800 : Int) = (-148127247050037309829195197 : Int) * 76974585416097800 * 68719476736 := by decide +kernel
  have hBridge717 : (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi) = N3.frac (-148127247050037309829195197) (5289653231764777647000780800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (8463445170823644235201249280 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-76685900301431981 : Int) * (15452879495 : Int) * (8463445170823644235201249280 : Int) = (-237003595264722515666425919 : Int) * 76974585416097800 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo) = N3.frac (-237003595264722515666425919) (8463445170823644235201249280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (105793064635295552940015616 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((38104794220758027006992625 : Int) * 5289653231764777647000780800 + (-148127247050037309829195197 : Int) * 105793064635295552940015616) * (5289653231764777647000780800 : Int) = (1757112463987864040520436053 : Int) * 105793064635295552940015616 * 5289653231764777647000780800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)) = N3.frac (1757112463987864040520436053) (5289653231764777647000780800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (8463445170823644235201249280 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (8463445170823644235201249280 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((19052397110485106186963625 : Int) * 8463445170823644235201249280 + (-237003595264722515666425919 : Int) * 52896532317647776470007808) * (8463445170823644235201249280 : Int) = (2811379942412894474247754081 : Int) * 52896532317647776470007808 * 8463445170823644235201249280 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)) = N3.frac (2811379942412894474247754081) (8463445170823644235201249280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G029082E2.g.lo = N3.frac (-100413235893) (549755813888) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G029082E2.g.hi = N3.frac (-200826471781) (1099511627776) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G029082E2.l.lo = N3.frac (398068140471) (549755813888) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G029082E2.l.hi = N3.frac (796136280943) (1099511627776) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G029082E2.a.lo = N3.frac (-88900621419) (68719476736) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G029082E2.a.hi = N3.frac (-711204971351) (549755813888) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-242497562211000 : Int) * (796136280943 : Int) * (52896532317647776470007808 : Int) = (-24132638414551164530621625 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge743 : (q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.hi) = N3.frac (-24132638414551164530621625) (52896532317647776470007808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-242497562211000 : Int) * (398068140471 : Int) * (26448266158823888235003904 : Int) = (-12066319207260426167672625 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge748 : (q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.lo) = N3.frac (-12066319207260426167672625) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-76685900301431981 : Int) * (-711204971351 : Int) * (42317225854118221176006246400 : Int) = (54539393526905574311380176331 : Int) * 76974585416097800 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.hi) = N3.frac (54539393526905574311380176331) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (76974585416097800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-76685900301431981 : Int) * (-88900621419 : Int) * (5289653231764777647000780800 : Int) = (6817424190872782526460201039 : Int) * 76974585416097800 * 68719476736 := by decide +kernel
  have hBridge758 : (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.lo) = N3.frac (6817424190872782526460201039) (5289653231764777647000780800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (52896532317647776470007808 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-24132638414551164530621625 : Int) * 42317225854118221176006246400 + (54539393526905574311380176331 : Int) * 52896532317647776470007808) * (42317225854118221176006246400 : Int) = (35233282795264642686882876331 : Int) * 52896532317647776470007808 * 42317225854118221176006246400 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.hi)) = N3.frac (35233282795264642686882876331) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-12066319207260426167672625 : Int) * 5289653231764777647000780800 + (6817424190872782526460201039 : Int) * 26448266158823888235003904) * (5289653231764777647000780800 : Int) = (4404160349420697292925676039 : Int) * 26448266158823888235003904 * 5289653231764777647000780800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.lo)) = N3.frac (4404160349420697292925676039) (5289653231764777647000780800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((59428294817318345188331945163 : Int) * 42317225854118221176006246400 - (34611760178644130159521614237 : Int) * 84634451708236442352012492800) * (84634451708236442352012492800 : Int) = (-9795225539969915130711283311 : Int) * 84634451708236442352012492800 * 42317225854118221176006246400 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))) = N3.frac (-9795225539969915130711283311) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (3385378068329457694080499712 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (2644826615882388823500390400 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((2377131792756098104239188365 : Int) * 2644826615882388823500390400 - (2163235011158949656437442641 : Int) * 3385378068329457694080499712) * (84634451708236442352012492800 : Int) = (-9795225538183936400018455387 : Int) * 3385378068329457694080499712 * 2644826615882388823500390400 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))) = N3.frac (-9795225538183936400018455387) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (2644826615882388823500390400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-9795225539969915130711283311 : Int) * (2644826615882388823500390400000000000000 : Int) = (-22855526259929801971659661059 : Int) * 93750000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)))) = N3.frac (-22855526259929801971659661059) (2644826615882388823500390400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-9795225538183936400018455387 : Int) * (7934479847647166470501171200000000000000 : Int) = (-68566578767287554800129187709 : Int) * 93750000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)))) = N3.frac (-68566578767287554800129187709) (7934479847647166470501171200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (2644826615882388823500390400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (2644826615882388823500390400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 2644826615882388823500390400000000000000 + (-22855526259929801971659661059 : Int) * 1) * (2644826615882388823500390400000000000000 : Int) = (-22855526259929801971659661059 : Int) * 1 * 2644826615882388823500390400000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) = N3.frac (-22855526259929801971659661059) (2644826615882388823500390400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 7934479847647166470501171200000000000000 + (-68566578767287554800129187709 : Int) * 1) * (7934479847647166470501171200000000000000 : Int) = (-68566578767287554800129187709 : Int) * 1 * 7934479847647166470501171200000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) = N3.frac (-68566578767287554800129187709) (7934479847647166470501171200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (2644826615882388823500390400 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((2163235011158949656437442641 : Int) * 84634451708236442352012492800 - (75582711310900672702238062233 : Int) * 2644826615882388823500390400) * (84634451708236442352012492800 : Int) = (-6359190953814283696239897721 : Int) * 2644826615882388823500390400 * 84634451708236442352012492800 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))) = N3.frac (-6359190953814283696239897721) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((34611760178644130159521614237 : Int) * 84634451708236442352012492800 - (75582711310723051145414098271 : Int) * 42317225854118221176006246400) * (84634451708236442352012492800 : Int) = (-6359190953434790826370869797 : Int) * 42317225854118221176006246400 * 84634451708236442352012492800 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))) = N3.frac (-6359190953434790826370869797) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-6359190953814283696239897721 : Int) * (1 : Int) = (0 : Int) * 1 * 84634451708236442352012492800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-6359190953434790826370869797 : Int) * (1 : Int) = (0 : Int) * 1 * 84634451708236442352012492800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (2644826615882388823500390400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (2644826615882388823500390400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-22855526259929801971659661059 : Int) * 1 + (0 : Int) * 2644826615882388823500390400000000000000) * (2644826615882388823500390400000000000000 : Int) = (-22855526259929801971659661059 : Int) * 2644826615882388823500390400000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) = N3.frac (-22855526259929801971659661059) (2644826615882388823500390400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-68566578767287554800129187709 : Int) * 1 + (0 : Int) * 7934479847647166470501171200000000000000) * (7934479847647166470501171200000000000000 : Int) = (-68566578767287554800129187709 : Int) * 7934479847647166470501171200000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) = N3.frac (-68566578767287554800129187709) (7934479847647166470501171200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((75582711310723051145414098271 : Int) * 21158612927059110588003123200 - (19837020880434706438865444351 : Int) * 84634451708236442352012492800) * (84634451708236442352012492800 : Int) = (-3765372211015774610047679133 : Int) * 84634451708236442352012492800 * 21158612927059110588003123200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))) = N3.frac (-3765372211015774610047679133) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((75582711310900672702238062233 : Int) * 42317225854118221176006246400 - (39674041745745753242236906721 : Int) * 84634451708236442352012492800) * (84634451708236442352012492800 : Int) = (-3765372180590833782235751209 : Int) * 84634451708236442352012492800 * 42317225854118221176006246400 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))) = N3.frac (-3765372180590833782235751209) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (423172258541182211760062464000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-3765372211015774610047679133 : Int) * (423172258541182211760062464000000000000 : Int) = (-5407207855716498026395014367004972883 : Int) * 15000000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)))) = N3.frac (-5407207855716498026395014367004972883) (423172258541182211760062464000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (1269516775623546635280187392000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-3765372180590833782235751209 : Int) * (1269516775623546635280187392000000000000 : Int) = (-16221623436075616251733480103645209877 : Int) * 15000000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)))) = N3.frac (-16221623436075616251733480103645209877) (1269516775623546635280187392000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (2644826615882388823500390400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (423172258541182211760062464000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (10579306463529555294001561600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-22855526259929801971659661059 : Int) * 423172258541182211760062464000000000000 + (-5407207855716498026395014367004972883 : Int) * 2644826615882388823500390400000000000000) * (10579306463529555294001561600000000000000 : Int) = (-135180196484334555699594567061762966311 : Int) * 2644826615882388823500390400000000000000 * 423172258541182211760062464000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) = N3.frac (-135180196484334555699594567061762966311) (10579306463529555294001561600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (1269516775623546635280187392000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (10579306463529555294001561600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-68566578767287554800129187709 : Int) * 1269516775623546635280187392000000000000 + (-16221623436075616251733480103645209877 : Int) * 7934479847647166470501171200000000000000) * (10579306463529555294001561600000000000000 : Int) = (-135180195392052240454162407263882332587 : Int) * 7934479847647166470501171200000000000000 * 1269516775623546635280187392000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) = N3.frac (-135180195392052240454162407263882332587) (10579306463529555294001561600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((39674041745745753242236906721 : Int) * 84634451708236442352012492800 - (81283927104246236940616308463 : Int) * 42317225854118221176006246400) * (84634451708236442352012492800 : Int) = (-1935843612754730456142495021 : Int) * 42317225854118221176006246400 * 84634451708236442352012492800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))) = N3.frac (-1935843612754730456142495021) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((19837020880434706438865444351 : Int) * 84634451708236442352012492800 - (81283927104020115871350144501 : Int) * 21158612927059110588003123200) * (84634451708236442352012492800 : Int) = (-1935843582281290115888367097 : Int) * 21158612927059110588003123200 * 84634451708236442352012492800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))) = N3.frac (-1935843582281290115888367097) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (10579306463529555294001561600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-1935843612754730456142495021 : Int) * (10579306463529555294001561600000000000000 : Int) = (-133533933935652182048268437181477226703 : Int) * 375000000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)))) = N3.frac (-133533933935652182048268437181477226703) (10579306463529555294001561600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (31737919390588665882004684800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-1935843582281290115888367097 : Int) * (31737919390588665882004684800000000000000 : Int) = (-400601795500809176011500799032220192313 : Int) * 375000000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)))) = N3.frac (-400601795500809176011500799032220192313) (31737919390588665882004684800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (10579306463529555294001561600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (10579306463529555294001561600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (5289653231764777647000780800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-135180196484334555699594567061762966311 : Int) * 10579306463529555294001561600000000000000 + (-133533933935652182048268437181477226703 : Int) * 10579306463529555294001561600000000000000) * (5289653231764777647000780800000000000000 : Int) = (-134357065209993368873931502121620096507 : Int) * 10579306463529555294001561600000000000000 * 10579306463529555294001561600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) = N3.frac (-134357065209993368873931502121620096507) (5289653231764777647000780800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (10579306463529555294001561600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (31737919390588665882004684800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-135180195392052240454162407263882332587 : Int) * 31737919390588665882004684800000000000000 + (-400601795500809176011500799032220192313 : Int) * 10579306463529555294001561600000000000000) * (15868959695294332941002342400000000000000 : Int) = (-403071190838482948686994010411933595037 : Int) * 10579306463529555294001561600000000000000 * 31737919390588665882004684800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) = N3.frac (-403071190838482948686994010411933595037) (15868959695294332941002342400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((81283927104020115871350144501 : Int) * 84634451708236442352012492800 - (81970175999024168313465185657 : Int) * 84634451708236442352012492800) * (21158612927059110588003123200 : Int) = (-171562223751013110528760289 : Int) * 84634451708236442352012492800 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))) = N3.frac (-171562223751013110528760289) (21158612927059110588003123200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (16926890341647288470402498560 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((81283927104246236940616308463 : Int) * 16926890341647288470402498560 - (16394035199764459400084024339 : Int) * 84634451708236442352012492800) * (5289653231764777647000780800 : Int) = (-42890555911003753737738327 : Int) * 84634451708236442352012492800 * 16926890341647288470402498560 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))) = N3.frac (-42890555911003753737738327) (5289653231764777647000780800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (158689596952943329410023424000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-171562223751013110528760289 : Int) * (158689596952943329410023424000000000000 : Int) = (-895054504571188011314689827389348893 : Int) * 7500000000 * 21158612927059110588003123200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)))) = N3.frac (-895054504571188011314689827389348893) (158689596952943329410023424000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (13224133079411944117501952000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-42890555911003753737738327 : Int) * (13224133079411944117501952000000000000 : Int) = (-74587875334414164690494320909040233 : Int) * 7500000000 * 5289653231764777647000780800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)))) = N3.frac (-74587875334414164690494320909040233) (13224133079411944117501952000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (5289653231764777647000780800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (158689596952943329410023424000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-134357065209993368873931502121620096507 : Int) * 158689596952943329410023424000000000000 + (-895054504571188011314689827389348893 : Int) * 5289653231764777647000780800000000000000) * (15868959695294332941002342400000000000000 : Int) = (-492576646087098907753263489103795178821 : Int) * 5289653231764777647000780800000000000000 * 158689596952943329410023424000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))))) = N3.frac (-492576646087098907753263489103795178821) (15868959695294332941002342400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (13224133079411944117501952000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-403071190838482948686994010411933595037 : Int) * 13224133079411944117501952000000000000 + (-74587875334414164690494320909040233 : Int) * 15868959695294332941002342400000000000000) * (15868959695294332941002342400000000000000 : Int) = (-492576641239779946315587195502781874637 : Int) * 15868959695294332941002342400000000000000 * 13224133079411944117501952000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))))) = N3.frac (-492576641239779946315587195502781874637) (15868959695294332941002342400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (16926890341647288470402498560 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((16394035199764459400084024339 : Int) * 42317225854118221176006246400 - (40907256155525870368833172047 : Int) * 16926890341647288470402498560) * (84634451708236442352012492800 : Int) = (155663687770556262753777601 : Int) * 16926890341647288470402498560 * 42317225854118221176006246400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo))) = N3.frac (155663687770556262753777601) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (3385378068329457694080499712 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((81970175999024168313465185657 : Int) * 21158612927059110588003123200 - (20453628077663967843713120033 : Int) * 84634451708236442352012492800) * (3385378068329457694080499712 : Int) = (6226547534731877544508221 : Int) * 84634451708236442352012492800 * 21158612927059110588003123200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi))) = N3.frac (6226547534731877544508221) (3385378068329457694080499712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (155663687770556262753777601 : Int) * (7934479847647166470501171200000000000000 : Int) = (12517648991284056679187837927168207131 : Int) * 93750000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)))) = N3.frac (12517648991284056679187837927168207131) (7934479847647166470501171200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (3385378068329457694080499712 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (105793064635295552940015616000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (6226547534731877544508221 : Int) * (105793064635295552940015616000000000000 : Int) = (166901987191349262950956586630262117 : Int) * 93750000000 * 3385378068329457694080499712 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)))) = N3.frac (166901987191349262950956586630262117) (105793064635295552940015616000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-492576646087098907753263489103795178821 : Int) * 7934479847647166470501171200000000000000 + (12517648991284056679187837927168207131 : Int) * 15868959695294332941002342400000000000000) * (15868959695294332941002342400000000000000 : Int) = (-467541348104530794394887813249458764559 : Int) * 15868959695294332941002342400000000000000 * 7934479847647166470501171200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo))))) = N3.frac (-467541348104530794394887813249458764559) (15868959695294332941002342400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (105793064635295552940015616000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-492576641239779946315587195502781874637 : Int) * 105793064635295552940015616000000000000 + (166901987191349262950956586630262117 : Int) * 15868959695294332941002342400000000000000) * (15868959695294332941002342400000000000000 : Int) = (-467541343161077556872943707508242557087 : Int) * 15868959695294332941002342400000000000000 * 105793064635295552940015616000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi))))) = N3.frac (-467541343161077556872943707508242557087) (15868959695294332941002342400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((20453628077663967843713120033 : Int) * 84634451708236442352012492800 - (81094938253135924731186388461 : Int) * 21158612927059110588003123200) * (84634451708236442352012492800 : Int) = (719574057519946643666091671 : Int) * 21158612927059110588003123200 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo))) = N3.frac (719574057519946643666091671) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (16926890341647288470402498560 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((40907256155525870368833172047 : Int) * 84634451708236442352012492800 - (81094938252667306099709224499 : Int) * 42317225854118221176006246400) * (16926890341647288470402498560 : Int) = (143914811676886927591423919 : Int) * 42317225854118221176006246400 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi))) = N3.frac (143914811676886927591423919) (16926890341647288470402498560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (719574057519946643666091671 : Int) * (7934479847647166470501171200000000000000 : Int) = (67460067891775423786176147512583908329 : Int) * 93750000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)))) = N3.frac (67460067891775423786176147512583908329) (7934479847647166470501171200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (16926890341647288470402498560 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (1586895969529433294100234240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (143914811676886927591423919 : Int) * (1586895969529433294100234240000000000000 : Int) = (13492013594564234650019105478658576081 : Int) * 93750000000 * 16926890341647288470402498560 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)))) = N3.frac (13492013594564234650019105478658576081) (1586895969529433294100234240000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (5289653231764777647000780800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-467541348104530794394887813249458764559 : Int) * 7934479847647166470501171200000000000000 + (67460067891775423786176147512583908329 : Int) * 15868959695294332941002342400000000000000) * (5289653231764777647000780800000000000000 : Int) = (-110873737440326648940845172741430315967 : Int) * 15868959695294332941002342400000000000000 * 7934479847647166470501171200000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo))))) = N3.frac (-110873737440326648940845172741430315967) (5289653231764777647000780800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (1586895969529433294100234240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (5289653231764777647000780800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-467541343161077556872943707508242557087 : Int) * 1586895969529433294100234240000000000000 + (13492013594564234650019105478658576081 : Int) * 15868959695294332941002342400000000000000) * (5289653231764777647000780800000000000000 : Int) = (-110873735738478403457584217573885598759 : Int) * 15868959695294332941002342400000000000000 * 1586895969529433294100234240000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi))))) = N3.frac (-110873735738478403457584217573885598759) (5289653231764777647000780800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((81094938252667306099709224499 : Int) * 84634451708236442352012492800 - (79999455346014028571047985253 : Int) * 84634451708236442352012492800) * (42317225854118221176006246400 : Int) = (547741453326638764330619623 : Int) * 84634451708236442352012492800 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))) = N3.frac (547741453326638764330619623) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (8463445170823644235201249280 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((81094938253135924731186388461 : Int) * 84634451708236442352012492800 - (79999455345812157258002921291 : Int) * 84634451708236442352012492800) * (8463445170823644235201249280 : Int) = (109548290732376747318346717 : Int) * 84634451708236442352012492800 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))) = N3.frac (109548290732376747318346717) (8463445170823644235201249280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (3967239923823583235250585600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (547741453326638764330619623 : Int) * (3967239923823583235250585600000000000000 : Int) = (51350761248824642702668950891919380377 : Int) * 93750000000 * 42317225854118221176006246400 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo)))) = N3.frac (51350761248824642702668950891919380377) (3967239923823583235250585600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (8463445170823644235201249280 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (793447984764716647050117120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (109548290732376747318346717 : Int) * (793447984764716647050117120000000000000 : Int) = (10270152256050771770362627971431653283 : Int) * 93750000000 * 8463445170823644235201249280 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi)))) = N3.frac (10270152256050771770362627971431653283) (793447984764716647050117120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (5289653231764777647000780800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (3967239923823583235250585600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-110873737440326648940845172741430315967 : Int) * 3967239923823583235250585600000000000000 + (51350761248824642702668950891919380377 : Int) * 5289653231764777647000780800000000000000) * (15868959695294332941002342400000000000000 : Int) = (-127218167325681376011859714656613426393 : Int) * 5289653231764777647000780800000000000000 * 3967239923823583235250585600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))))) = N3.frac (-127218167325681376011859714656613426393) (15868959695294332941002342400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (5289653231764777647000780800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (793447984764716647050117120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-110873735738478403457584217573885598759 : Int) * 793447984764716647050117120000000000000 + (10270152256050771770362627971431653283 : Int) * 5289653231764777647000780800000000000000) * (15868959695294332941002342400000000000000 : Int) = (-127218162094419774965500093293023730617 : Int) * 5289653231764777647000780800000000000000 * 793447984764716647050117120000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))))) = N3.frac (-127218162094419774965500093293023730617) (15868959695294332941002342400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-128037661871483046870149535731 : Int) * 84634451708236442352012492800 - (-48127365491067618344986637367 : Int) * 84634451708236442352012492800) * (21158612927059110588003123200 : Int) = (-19977574095103857131290724591 : Int) * 84634451708236442352012492800 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo))) = N3.frac (-19977574095103857131290724591) (21158612927059110588003123200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (2115861292705911058800312320 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-128037661870820430188903571769 : Int) * 84634451708236442352012492800 - (-48127365491269489658031701329 : Int) * 84634451708236442352012492800) * (2115861292705911058800312320 : Int) = (-1997757409488773513271796761 : Int) * 84634451708236442352012492800 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi))) = N3.frac (-1997757409488773513271796761) (2115861292705911058800312320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (3967239923823583235250585600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-19977574095103857131290724591 : Int) * (3967239923823583235250585600000000000000 : Int) = (-2914910671305143113936647705900624891481 : Int) * 187500000000 * 21158612927059110588003123200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)))) = N3.frac (-2914910671305143113936647705900624891481) (3967239923823583235250585600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (2115861292705911058800312320 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (132241330794119441175019520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-1997757409488773513271796761 : Int) * (132241330794119441175019520000000000000 : Int) = (-97163689042453631293962100216762259317 : Int) * 187500000000 * 2115861292705911058800312320 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)))) = N3.frac (-97163689042453631293962100216762259317) (132241330794119441175019520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (3967239923823583235250585600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (3967239923823583235250585600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 3967239923823583235250585600000000000000 + (-2914910671305143113936647705900624891481 : Int) * 1) * (3967239923823583235250585600000000000000 : Int) = (-2914910671305143113936647705900624891481 : Int) * 1 * 3967239923823583235250585600000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo))))) = N3.frac (-2914910671305143113936647705900624891481) (3967239923823583235250585600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (132241330794119441175019520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (132241330794119441175019520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 132241330794119441175019520000000000000 + (-97163689042453631293962100216762259317 : Int) * 1) * (132241330794119441175019520000000000000 : Int) = (-97163689042453631293962100216762259317 : Int) * 1 * 132241330794119441175019520000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi))))) = N3.frac (-97163689042453631293962100216762259317) (132241330794119441175019520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (4231722585411822117600624640 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-8217348062682378605409301261 : Int) * 84634451708236442352012492800 - (-128037661870820430188903571769 : Int) * 4231722585411822117600624640) * (84634451708236442352012492800 : Int) = (-36309299382827141919282453451 : Int) * 4231722585411822117600624640 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo))) = N3.frac (-36309299382827141919282453451) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-82173480626722850397570480629 : Int) * 84634451708236442352012492800 - (-128037661871483046870149535731 : Int) * 42317225854118221176006246400) * (84634451708236442352012492800 : Int) = (-36309299381962653924991425527 : Int) * 42317225854118221176006246400 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi))) = N3.frac (-36309299381962653924991425527) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (25390335512470932705603747840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-36309299382827141919282453451 : Int) * (25390335512470932705603747840000000000000 : Int) = (-2367651986114277295685264415169604472031 : Int) * 300000000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)))) = N3.frac (-2367651986114277295685264415169604472031) (25390335512470932705603747840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (25390335512470932705603747840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-36309299381962653924991425527 : Int) * (25390335512470932705603747840000000000000 : Int) = (-2367651986057905877028170782325039140187 : Int) * 300000000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)))) = N3.frac (-2367651986057905877028170782325039140187) (25390335512470932705603747840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (3967239923823583235250585600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (25390335512470932705603747840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-2914910671305143113936647705900624891481 : Int) * 25390335512470932705603747840000000000000 + (-2367651986114277295685264415169604472031 : Int) * 3967239923823583235250585600000000000000) * (126951677562354663528018739200000000000000 : Int) = (-105115401412335966124399048664668018887547 : Int) * 3967239923823583235250585600000000000000 * 25390335512470932705603747840000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo))))) = N3.frac (-105115401412335966124399048664668018887547) (126951677562354663528018739200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (132241330794119441175019520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (25390335512470932705603747840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (25390335512470932705603747840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-97163689042453631293962100216762259317 : Int) * 25390335512470932705603747840000000000000 + (-2367651986057905877028170782325039140187 : Int) * 132241330794119441175019520000000000000) * (25390335512470932705603747840000000000000 : Int) = (-21023080282209003085468894023943392929051 : Int) * 132241330794119441175019520000000000000 * 25390335512470932705603747840000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi))))) = N3.frac (-21023080282209003085468894023943392929051) (25390335512470932705603747840000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (1322413307941194411750195200 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-93374432284322623455788092757 : Int) * 42317225854118221176006246400 - (-82173480626722850397570480629 : Int) * 42317225854118221176006246400) * (1322413307941194411750195200 : Int) = (-350029739299992908069300379 : Int) * 42317225854118221176006246400 * 42317225854118221176006246400 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo))) = N3.frac (-350029739299992908069300379) (1322413307941194411750195200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (4231722585411822117600624640 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-11671804035523164145616738847 : Int) * 4231722585411822117600624640 - (-8217348062682378605409301261 : Int) * 5289653231764777647000780800) * (21158612927059110588003123200 : Int) = (-5600475828680763555420449083 : Int) * 5289653231764777647000780800 * 4231722585411822117600624640 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi))) = N3.frac (-5600475828680763555420449083) (21158612927059110588003123200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (1322413307941194411750195200 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (661206653970597205875097600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-350029739299992908069300379 : Int) * (661206653970597205875097600000000000000 : Int) = (-780278800360796038519929733076385231 : Int) * 500000000000 * 1322413307941194411750195200 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)))) = N3.frac (-780278800360796038519929733076385231) (661206653970597205875097600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (10579306463529555294001561600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-5600475828680763555420449083 : Int) * (10579306463529555294001561600000000000000 : Int) = (-12484460805507190233914779988588283887 : Int) * 500000000000 * 21158612927059110588003123200 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)))) = N3.frac (-12484460805507190233914779988588283887) (10579306463529555294001561600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (661206653970597205875097600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-105115401412335966124399048664668018887547 : Int) * 661206653970597205875097600000000000000 + (-780278800360796038519929733076385231 : Int) * 126951677562354663528018739200000000000000) * (126951677562354663528018739200000000000000 : Int) = (-105265214942005238963794875173418684851899 : Int) * 126951677562354663528018739200000000000000 * 661206653970597205875097600000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo))))) = N3.frac (-105265214942005238963794875173418684851899) (126951677562354663528018739200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (25390335512470932705603747840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (10579306463529555294001561600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-21023080282209003085468894023943392929051 : Int) * 10579306463529555294001561600000000000000 + (-12484460805507190233914779988588283887 : Int) * 25390335512470932705603747840000000000000) * (126951677562354663528018739200000000000000 : Int) = (-105265214940711101710151447479580024051899 : Int) * 25390335512470932705603747840000000000000 * 10579306463529555294001561600000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi))))) = N3.frac (-105265214940711101710151447479580024051899) (126951677562354663528018739200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-202768787112816029079089658479 : Int) * 5289653231764777647000780800 - (-11671804035523164145616738847 : Int) * 84634451708236442352012492800) * (84634451708236442352012492800 : Int) = (-16019922544445402749221836927 : Int) * 84634451708236442352012492800 * 5289653231764777647000780800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo))) = N3.frac (-16019922544445402749221836927) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-202768787112347410447612494517 : Int) * 42317225854118221176006246400 - (-93374432284322623455788092757 : Int) * 84634451708236442352012492800) * (84634451708236442352012492800 : Int) = (-16019922543702163536036309003 : Int) * 84634451708236442352012492800 * 42317225854118221176006246400 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi))) = N3.frac (-16019922543702163536036309003) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-16019922544445402749221836927 : Int) * (1 : Int) = (0 : Int) * 1 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-16019922543702163536036309003 : Int) * (1 : Int) = (0 : Int) * 1 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-105265214942005238963794875173418684851899 : Int) * 1 + (0 : Int) * 126951677562354663528018739200000000000000) * (126951677562354663528018739200000000000000 : Int) = (-105265214942005238963794875173418684851899 : Int) * 126951677562354663528018739200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo))))) = N3.frac (-105265214942005238963794875173418684851899) (126951677562354663528018739200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-105265214940711101710151447479580024051899 : Int) * 1 + (0 : Int) * 126951677562354663528018739200000000000000) * (126951677562354663528018739200000000000000 : Int) = (-105265214940711101710151447479580024051899 : Int) * 126951677562354663528018739200000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi))))) = N3.frac (-105265214940711101710151447479580024051899) (126951677562354663528018739200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (8463445170823644235201249280 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((59428294817318345188331945163 : Int) * 84634451708236442352012492800 - (79999455346014028571047985253 : Int) * 84634451708236442352012492800) * (8463445170823644235201249280 : Int) = (-2057116052869568338271604009 : Int) * 84634451708236442352012492800 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))) = N3.frac (-2057116052869568338271604009) (8463445170823644235201249280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (3385378068329457694080499712 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((2377131792756098104239188365 : Int) * 84634451708236442352012492800 - (79999455345812157258002921291 : Int) * 3385378068329457694080499712) * (42317225854118221176006246400 : Int) = (-10285580263454852326011606083 : Int) * 3385378068329457694080499712 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))) = N3.frac (-10285580263454852326011606083) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (2644826615882388823500390400 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((1757112463987864040520436053 : Int) * 5289653231764777647000780800 - (4404160349420697292925676039 : Int) * 5289653231764777647000780800) * (2644826615882388823500390400 : Int) = (-1323523942716416626202619993 : Int) * 5289653231764777647000780800 * 5289653231764777647000780800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.lo))) = N3.frac (-1323523942716416626202619993) (2644826615882388823500390400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (8463445170823644235201249280 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((2811379942412894474247754081 : Int) * 42317225854118221176006246400 - (35233282795264642686882876331 : Int) * 8463445170823644235201249280) * (21158612927059110588003123200 : Int) = (-10588191541600085157822052963 : Int) * 8463445170823644235201249280 * 42317225854118221176006246400 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.hi))) = N3.frac (-10588191541600085157822052963) (21158612927059110588003123200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (8463445170823644235201249280 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (2644826615882388823500390400 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-2057116052869568338271604009 : Int) * 2644826615882388823500390400 + (-1323523942716416626202619993 : Int) * 8463445170823644235201249280) * (42317225854118221176006246400 : Int) = (-31461963347810507710599939933 : Int) * 8463445170823644235201249280 * 2644826615882388823500390400 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.lo)))) = N3.frac (-31461963347810507710599939933) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (21158612927059110588003123200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-10285580263454852326011606083 : Int) * 21158612927059110588003123200 + (-10588191541600085157822052963 : Int) * 42317225854118221176006246400) * (42317225854118221176006246400 : Int) = (-31461963346655022641655712009 : Int) * 42317225854118221176006246400 * 21158612927059110588003123200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.hi)))) = N3.frac (-31461963346655022641655712009) (42317225854118221176006246400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (25223032149146927104000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-242497562211000 : Int) * (157148464642155793327314923 : Int) * (25223032149146927104000000000000000000 : Int) = (-38108119580924308345544609225781174753 : Int) * 384872927080489 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G029082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-38108119580924308345544609225781174753) (25223032149146927104000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (201784257193175416832000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-242497562211000 : Int) * (1257187716482548928405104471 : Int) * (201784257193175416832000000000000000000 : Int) = (-304864956488631938861768206466276745381 : Int) * 384872927080489 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G029082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-304864956488631938861768206466276745381) (201784257193175416832000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (8463445170823644235201249280 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-48127365491269489658031701329 : Int) * 8463445170823644235201249280 - (2811379942412894474247754081 : Int) * 84634451708236442352012492800) * (84634451708236442352012492800 : Int) = (-76241164915398434400509242139 : Int) * 84634451708236442352012492800 * 8463445170823644235201249280 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo))) = N3.frac (-76241164915398434400509242139) (84634451708236442352012492800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (5289653231764777647000780800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (16926890341647288470402498560 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-48127365491067618344986637367 : Int) * 5289653231764777647000780800 - (1757112463987864040520436053 : Int) * 84634451708236442352012492800) * (16926890341647288470402498560 : Int) = (-15248232982974688598662722843 : Int) * 84634451708236442352012492800 * 5289653231764777647000780800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi))) = N3.frac (-15248232982974688598662722843) (16926890341647288470402498560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (25223032149146927104000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (84634451708236442352012492800 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-38108119580924308345544609225781174753 : Int) * 84634451708236442352012492800 + (-76241164915398434400509242139 : Int) * 25223032149146927104000000000000000000) * (12914192460363226677248000000000000000000 : Int) = (-31144835758666649559519981607407334520411 : Int) * 25223032149146927104000000000000000000 * 84634451708236442352012492800 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)))) = N3.frac (-31144835758666649559519981607407334520411) (12914192460363226677248000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (201784257193175416832000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (16926890341647288470402498560 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-304864956488631938861768206466276745381 : Int) * 16926890341647288470402498560 + (-15248232982974688598662722843 : Int) * 201784257193175416832000000000000000000) * (12914192460363226677248000000000000000000 : Int) = (-31144835748425740442334075586003576938759 : Int) * 201784257193175416832000000000000000000 * 16926890341647288470402498560 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)))) = N3.frac (-31144835748425740442334075586003576938759) (12914192460363226677248000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-31144835758666649559519981607407334520411 : Int) * 1 + (0 : Int) * 12914192460363226677248000000000000000000) * (12914192460363226677248000000000000000000 : Int) = (-31144835758666649559519981607407334520411 : Int) * 12914192460363226677248000000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)))) + (0 : Rat)) = N3.frac (-31144835758666649559519981607407334520411) (12914192460363226677248000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-31144835748425740442334075586003576938759 : Int) * 1 + (0 : Int) * 12914192460363226677248000000000000000000) * (12914192460363226677248000000000000000000 : Int) = (-31144835748425740442334075586003576938759 : Int) * 12914192460363226677248000000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)))) + (0 : Rat)) = N3.frac (-31144835748425740442334075586003576938759) (12914192460363226677248000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-31461963347810507710599939933 : Int) * 12914192460363226677248000000000000000000 - (-31144835748425740442334075586003576938759 : Int) * 42317225854118221176006246400) * (12914192460363226677248000000000000000000 : Int) = (21543406504098803274792590010747229282509 : Int) * 42317225854118221176006246400 * 12914192460363226677248000000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.lo)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)))) + (0 : Rat))) = N3.frac (21543406504098803274792590010747229282509) (12914192460363226677248000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (42317225854118221176006246400 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-31461963346655022641655712009 : Int) * 12914192460363226677248000000000000000000 - (-31144835758666649559519981607407334520411 : Int) * 42317225854118221176006246400) * (12914192460363226677248000000000000000000 : Int) = (21543406514692338450616260901535752489161 : Int) * 42317225854118221176006246400 * 12914192460363226677248000000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.hi)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)))) + (0 : Rat))) = N3.frac (21543406514692338450616260901535752489161) (12914192460363226677248000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-127218167325681376011859714656613426393 : Int) * (7934479847647166470501171200000000000000 : Int) = (-127218167325681376011859714656613426393 : Int) * 1 * 15868959695294332941002342400000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo)))))) = N3.frac (-127218167325681376011859714656613426393) (7934479847647166470501171200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (15868959695294332941002342400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-127218162094419774965500093293023730617 : Int) * (7934479847647166470501171200000000000000 : Int) = (-127218162094419774965500093293023730617 : Int) * 1 * 15868959695294332941002342400000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi)))))) = N3.frac (-127218162094419774965500093293023730617) (7934479847647166470501171200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (4959049904779479044063232000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((21543406504098803274792590010747229282509 : Int) * 7934479847647166470501171200000000000000 - (-127218162094419774965500093293023730617 : Int) * 12914192460363226677248000000000000000000) * (4959049904779479044063232000000000000000000 : Int) = (8352179448882952816873792122435075876119081 : Int) * 12914192460363226677248000000000000000000 * 7934479847647166470501171200000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.lo)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))))))) = N3.frac (8352179448882952816873792122435075876119081) (4959049904779479044063232000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (12914192460363226677248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (7934479847647166470501171200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (4959049904779479044063232000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((21543406514692338450616260901535752489161 : Int) * 7934479847647166470501171200000000000000 - (-127218167325681376011859714656613426393 : Int) * 12914192460363226677248000000000000000000) * (4959049904779479044063232000000000000000000 : Int) = (8352179456220408825044056507850112347333449 : Int) * 12914192460363226677248000000000000000000 * 7934479847647166470501171200000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.hi)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))))))) = N3.frac (8352179456220408825044056507850112347333449) (4959049904779479044063232000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (4959049904779479044063232000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (26448266158823888235003904000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((8352179448882952816873792122435075876119081 : Int) * 126951677562354663528018739200000000000000 - (-105265214940711101710151447479580024051899 : Int) * 4959049904779479044063232000000000000000000) * (26448266158823888235003904000000000000000000 : Int) = (66475210173357227879608442877899576350114057 : Int) * 4959049904779479044063232000000000000000000 * 126951677562354663528018739200000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.lo)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)))))) = N3.frac (66475210173357227879608442877899576350114057) (26448266158823888235003904000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (4959049904779479044063232000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (126951677562354663528018739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (79344798476471664705011712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((8352179456220408825044056507850112347333449 : Int) * 126951677562354663528018739200000000000000 - (-105265214942005238963794875173418684851899 : Int) * 4959049904779479044063232000000000000000000) * (79344798476471664705011712000000000000000000 : Int) = (199425630638279815553076701108988475589772059 : Int) * 4959049904779479044063232000000000000000000 * 126951677562354663528018739200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.hi)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)))))) = N3.frac (199425630638279815553076701108988475589772059) (79344798476471664705011712000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (79729130389 : Int) * (549755813888 : Int) = (79729130389 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G029082FS48.d.lo) = N3.frac (79729130389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (9966141405 : Int) * (68719476736 : Int) = (9966141405 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G029082FS48.d.hi) = N3.frac (9966141405) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (26448266158823888235003904000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (26448266158823888235003904000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((66475210173357227879608442877899576350114057 : Int) * 68719476736 - (9966141405 : Int) * 26448266158823888235003904000000000000000000) * (26448266158823888235003904000000000000000000 : Int) = (62639512159116820689061397877899576350114057 : Int) * 26448266158823888235003904000000000000000000 * 68719476736 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.lo)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G029082FS48.d.hi)) = N3.frac (62639512159116820689061397877899576350114057) (26448266158823888235003904000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (79344798476471664705011712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (79344798476471664705011712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((199425630638279815553076701108988475589772059 : Int) * 549755813888 - (79729130389 : Int) * 79344798476471664705011712000000000000000000) * (79344798476471664705011712000000000000000000 : Int) = (187918536718381166835996618233988475589772059 : Int) * 79344798476471664705011712000000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.hi)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G029082FS48.d.lo)) = N3.frac (187918536718381166835996618233988475589772059) (79344798476471664705011712000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G029082D.lo = N3.frac (62639512159116820689061397877899576350114057) (26448266158823888235003904000000000000000000) := by simp only [q11EdgeS005G029082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G029082D.hi = N3.frac (187918536718381166835996618233988475589772059) (79344798476471664705011712000000000000000000) := by simp only [q11EdgeS005G029082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (26448266158823888235003904000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (26448266158823888235003904000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (62639512159116820689061397877899576350114057 : Int) * 26448266158823888235003904000000000000000000 = (62639512159116820689061397877899576350114057 : Int) * 26448266158823888235003904000000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.lo)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G029082FS48.d.hi)) = q11EdgeS005G029082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (79344798476471664705011712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (79344798476471664705011712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (187918536718381166835996618233988475589772059 : Int) * 79344798476471664705011712000000000000000000 = (187918536718381166835996618233988475589772059 : Int) * 79344798476471664705011712000000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E2.l.hi) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E2.a.hi)))) - (((q11EdgeS005G029082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * q11EdgeS005G029082E0.l.lo) + (q11EdgeS005G029082Yp * q11EdgeS005G029082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 0 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 5 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 6 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 7 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082PE.getD 8 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 0 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 1 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 2 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 4 dflt).l.hi) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G029082Xp * (q11EdgeS005G029082FE.getD 3 dflt).l.lo) + (q11EdgeS005G029082Yp * (q11EdgeS005G029082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G029082FS48.d.lo)) = q11EdgeS005G029082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G029082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S = q11EdgeS005G029082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S q11EdgeS005G029082X q11EdgeS005G029082Y q11EdgeS005G029082PE q11EdgeS005G029082FE q11EdgeS005G029082E0 q11EdgeS005G029082E2 q11LiteralS005G029082FS48 q11EdgeS005G029082W
    q11EdgeS005G029082X_exact q11EdgeS005G029082Y_exact q11EdgeS005G029082PE_exact q11EdgeS005G029082FE_exact q11EdgeS005G029082E0_exact q11EdgeS005G029082E2_exact q11LiteralS005G029082FS48_exact q11EdgeS005G029082WCore_exact
theorem q11EdgeS005G029082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S = (q11EdgeS005G029082W, q11EdgeS005G029082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S q11EdgeS005G029082X q11EdgeS005G029082Y q11EdgeS005G029082Xp q11EdgeS005G029082Yp q11EdgeS005G029082PE q11EdgeS005G029082FE q11EdgeS005G029082E0 q11EdgeS005G029082E2 q11LiteralS005G029082FS48 q11EdgeS005G029082W q11EdgeS005G029082D
    q11EdgeS005G029082X_exact q11EdgeS005G029082Y_exact q11EdgeS005G029082Xp_exact q11EdgeS005G029082Yp_exact q11EdgeS005G029082PE_exact q11EdgeS005G029082FE_exact q11EdgeS005G029082E0_exact q11EdgeS005G029082E2_exact q11LiteralS005G029082FS48_exact q11EdgeS005G029082WCore_exact q11EdgeS005G029082DCore_exact
def q11EdgeS005G029082TAtanMagnitude : Rat := ((18970317 : Rat) / 5000000)
def q11EdgeS005G029082TAtanReduced : Rat := ((5000000 : Rat) / 18970317)
def q11EdgeS005G029082TAtanRatio : Rat := ((1029683 : Rat) / 80881268)
def q11EdgeS005G029082TAtanDown : Rat := ((13997659277 : Rat) / 1099511627776)
def q11EdgeS005G029082TAtanUp : Rat := ((6998829639 : Rat) / 549755813888)
def q11EdgeS005G029082TAtanIndex : Nat := 1
theorem q11EdgeS005G029082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G029082T = q11EdgeS005G029082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G029082T = N3.frac (18970317) (5000000) := by simp only [q11LiteralS005G029082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (5000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 5000000 ≤ (18970317 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G029082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082TAtanMagnitude = N3.frac (18970317) (5000000) := by simp only [q11EdgeS005G029082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18970317 : Int) * 5000000 = (18970317 : Int) * 5000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G029082T = q11EdgeS005G029082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G029082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082TAtanMagnitude = q11EdgeS005G029082TAtanReduced := by
  have hBridge1 : q11EdgeS005G029082TAtanMagnitude = N3.frac (18970317) (5000000) := by simp only [q11EdgeS005G029082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G029082TAtanReduced = N3.frac (5000000) (18970317) := by simp only [q11EdgeS005G029082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (5000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 5000000 < (18970317 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G029082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 5000000 * (18970317 : Int) = (5000000 : Int) * 1 * (18970317 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G029082TAtanMagnitude) = N3.frac (5000000) (18970317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G029082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G029082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G029082TAtanMagnitude) = N3.frac (5000000) (18970317) := hBridge14.trans hBridge13
  have hInt16 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5000000 : Int) * 18970317 = (5000000 : Int) * 18970317 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G029082TAtanMagnitude) = q11EdgeS005G029082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G029082TAtanIndex_exact : atIdx q11EdgeS005G029082TAtanReduced = q11EdgeS005G029082TAtanIndex := by
  have hBridge1 : q11EdgeS005G029082TAtanReduced = N3.frac (5000000) (18970317) := by simp only [q11EdgeS005G029082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (18970317 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 18970317 ≤ (5000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (18970317 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (5000000 : Int) * 8 < (3 : Int) * 18970317 := by decide +kernel
  have hBridge33 : q11EdgeS005G029082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G029082TAtanIndex]
theorem q11EdgeS005G029082TAtanRatio_exact : (q11EdgeS005G029082TAtanReduced - (q11EdgeS005G029082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082TAtanReduced * ((q11EdgeS005G029082TAtanIndex : Rat) / 4)) = q11EdgeS005G029082TAtanRatio := by
  have hBridge1 : q11EdgeS005G029082TAtanReduced = N3.frac (5000000) (18970317) := by simp only [q11EdgeS005G029082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G029082TAtanRatio = N3.frac (1029683) (80881268) := by simp only [q11EdgeS005G029082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G029082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G029082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G029082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G029082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (75881268 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((5000000 : Int) * 4 - (1 : Int) * 18970317) * (75881268 : Int) = (1029683 : Int) * 18970317 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G029082TAtanReduced - ((q11EdgeS005G029082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (1029683) (75881268) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5000000 : Int) * (1 : Int) * (18970317 : Int) = (1250000 : Int) * 18970317 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082TAtanReduced * ((q11EdgeS005G029082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (1250000) (18970317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18970317 + (1250000 : Int) * 1) * (18970317 : Int) = (20220317 : Int) * 1 * 18970317 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G029082TAtanReduced * ((q11EdgeS005G029082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (20220317) (18970317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75881268 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18970317 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80881268 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (20220317 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1029683 : Int) * 18970317 * (80881268 : Int) = (1029683 : Int) * 75881268 * (20220317 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G029082TAtanReduced - ((q11EdgeS005G029082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082TAtanReduced * ((q11EdgeS005G029082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (1029683) (80881268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (80881268 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (80881268 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1029683 : Int) * 80881268 = (1029683 : Int) * 80881268 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082TAtanReduced - ((q11EdgeS005G029082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082TAtanReduced * ((q11EdgeS005G029082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082TAtanDown_exact : rdn q11EdgeS005G029082TAtanRatio = q11EdgeS005G029082TAtanDown := by
  have hBridge1 : q11EdgeS005G029082TAtanRatio = N3.frac (1029683) (80881268) := by simp only [q11EdgeS005G029082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (80881268 : Nat) := by decide +kernel
  have hInt3 : (13997659277 : Int) * 80881268 ≤ (1029683 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1029683 : Int) * 1099511627776 < ((13997659277 : Int)+1) * 80881268 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G029082TAtanRatio * (1099511627776 : Rat)⌋ = (13997659277 : Int) := N3.floor_mul (13997659277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G029082TAtanRatio) = N3.frac (13997659277) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13997659277 : Int) * 1099511627776 = (13997659277 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G029082TAtanRatio) = q11EdgeS005G029082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G029082TAtanUp_exact : rup q11EdgeS005G029082TAtanRatio = q11EdgeS005G029082TAtanUp := by
  have hBridge1 : q11EdgeS005G029082TAtanRatio = N3.frac (1029683) (80881268) := by simp only [q11EdgeS005G029082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G029082TAtanRatio) = N3.frac (-1029683) (80881268) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (1029683) (80881268))
  have hInt3 : 0 < (80881268 : Nat) := by decide +kernel
  have hInt4 : (-13997659278 : Int) * 80881268 ≤ (-1029683 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-1029683 : Int) * 1099511627776 < ((-13997659278 : Int)+1) * 80881268 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G029082TAtanRatio) * (1099511627776 : Rat)⌋ = (-13997659278 : Int) := N3.floor_mul (-13997659278 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G029082TAtanRatio) = N3.frac (13997659278) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082TAtanUp = N3.frac (6998829639) (549755813888) := by simp only [q11EdgeS005G029082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13997659278 : Int) * 549755813888 = (6998829639 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G029082TAtanRatio) = q11EdgeS005G029082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G029082TAtanH0 : Rat := ((1278144641643584839851911475524976300472870626591373242784375490261047094944327128284458760622429651101600601260927153079979 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G029082TAtanH1 : Rat := ((352403592456808273380386571084403366182244111568387118711878058094672417845119989955946198644718029 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G029082TAtanH2 : Rat := ((174897612325590833630929816210392333692664668358459270964065384626937704059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G029082TAtanH3 : Rat := ((144670425506333141206357183489483344261774154381999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G029082TAtanH4 : Rat := ((13296420605573806064303375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G029082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082TAtanP1 : Rat := ((195934465234984162729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G029082TAtanP2 : Rat := ((38390314666919217470776666703449152727441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G029082TAtanP3 : Rat := ((7521985774465586022264140156273947445013934844147170127746489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G029082TAtanP4 : Rat := ((1473816260225072787456046749070616813580062997955182405333671856366613689234408481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G029082TAtanP5 : Rat := ((288771400801823896121633944847581871807455629005345739148038318246554482101359951149934942925361704649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G029082TAtanP6 : Rat := ((56580269991262641948304989395797283469726791347354470421639659264007812539857886166658922460106083838026349891425451827121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G029082TAtanH6_exact : hsum (-q11EdgeS005G029082TAtanDown ^ 2) 6 0 = q11EdgeS005G029082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G029082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G029082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G029082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G029082TAtanH5_exact : hsum (-q11EdgeS005G029082TAtanDown ^ 2) 5 1 = q11EdgeS005G029082TAtanH5 := by
  have hBridge1 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (-195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-195934465234984162729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH6)) = q11EdgeS005G029082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G029082TAtanDown ^ 2) 5 0 q11EdgeS005G029082TAtanH6 q11EdgeS005G029082TAtanH5
    q11EdgeS005G029082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_e3b95dcc8ec41edd : q11EdgeS005G029082TAtanH4 = N3.frac (13296420605573806064303375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanH4_exact : hsum (-q11EdgeS005G029082TAtanDown ^ 2) 4 2 = q11EdgeS005G029082TAtanH4 := by
  have hBridge1 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (-195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-195934465234984162729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-195934465234984162729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH5) = N3.frac (-195934465234984162729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-195934465234984162729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296420605573806064303375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH5)) = N3.frac (13296420605573806064303375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082TAtanH4 = N3.frac (13296420605573806064303375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3b95dcc8ec41edd
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13296420605573806064303375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296420605573806064303375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH5)) = q11EdgeS005G029082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G029082TAtanDown ^ 2) 4 1 q11EdgeS005G029082TAtanH5 q11EdgeS005G029082TAtanH4
    q11EdgeS005G029082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_e9a8029b27b585f7 : q11EdgeS005G029082TAtanH3 = N3.frac (144670425506333141206357183489483344261774154381999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanH3_exact : hsum (-q11EdgeS005G029082TAtanDown ^ 2) 3 3 = q11EdgeS005G029082TAtanH3 := by
  have hBridge1 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (-195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082TAtanH4 = N3.frac (13296420605573806064303375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3b95dcc8ec41edd
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-195934465234984162729 : Int) * (13296420605573806064303375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2605227060892527972516421346953526309023910375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH4) = N3.frac (-2605227060892527972516421346953526309023910375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2605227060892527972516421346953526309023910375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144670425506333141206357183489483344261774154381999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH4)) = N3.frac (144670425506333141206357183489483344261774154381999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082TAtanH3 = N3.frac (144670425506333141206357183489483344261774154381999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9a8029b27b585f7
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (144670425506333141206357183489483344261774154381999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144670425506333141206357183489483344261774154381999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH4)) = q11EdgeS005G029082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G029082TAtanDown ^ 2) 3 2 q11EdgeS005G029082TAtanH4 q11EdgeS005G029082TAtanH3
    q11EdgeS005G029082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_a9c26f106315dc8f : q11EdgeS005G029082TAtanH2 = N3.frac (174897612325590833630929816210392333692664668358459270964065384626937704059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanH2_exact : hsum (-q11EdgeS005G029082TAtanDown ^ 2) 2 4 = q11EdgeS005G029082TAtanH2 := by
  have hBridge1 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (-195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082TAtanH3 = N3.frac (144670425506333141206357183489483344261774154381999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9a8029b27b585f7
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-195934465234984162729 : Int) * (144670425506333141206357183489483344261774154381999 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-4049417493842999563327272631319874851247486445401177994725860206330753 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH3) = N3.frac (-4049417493842999563327272631319874851247486445401177994725860206330753) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-4049417493842999563327272631319874851247486445401177994725860206330753 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174897612325590833630929816210392333692664668358459270964065384626937704059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH3)) = N3.frac (174897612325590833630929816210392333692664668358459270964065384626937704059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082TAtanH2 = N3.frac (174897612325590833630929816210392333692664668358459270964065384626937704059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a9c26f106315dc8f
  have hInt23 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (174897612325590833630929816210392333692664668358459270964065384626937704059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174897612325590833630929816210392333692664668358459270964065384626937704059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH3)) = q11EdgeS005G029082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G029082TAtanDown ^ 2) 2 3 q11EdgeS005G029082TAtanH3 q11EdgeS005G029082TAtanH2
    q11EdgeS005G029082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_6390c750e5854170 : q11EdgeS005G029082TAtanH1 = N3.frac (352403592456808273380386571084403366182244111568387118711878058094672417845119989955946198644718029) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanH1_exact : hsum (-q11EdgeS005G029082TAtanDown ^ 2) 1 5 = q11EdgeS005G029082TAtanH1 := by
  have hBridge1 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (-195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082TAtanH2 = N3.frac (174897612325590833630929816210392333692664668358459270964065384626937704059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a9c26f106315dc8f
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-195934465234984162729 : Int) * (174897612325590833630929816210392333692664668358459270964065384626937704059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-34268470141890214792010433572732727202134620460588329383807195993836908685700797842545699817011 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH2) = N3.frac (-34268470141890214792010433572732727202134620460588329383807195993836908685700797842545699817011) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-34268470141890214792010433572732727202134620460588329383807195993836908685700797842545699817011 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352403592456808273380386571084403366182244111568387118711878058094672417845119989955946198644718029 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH2)) = N3.frac (352403592456808273380386571084403366182244111568387118711878058094672417845119989955946198644718029) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082TAtanH1 = N3.frac (352403592456808273380386571084403366182244111568387118711878058094672417845119989955946198644718029) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6390c750e5854170
  have hInt23 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (352403592456808273380386571084403366182244111568387118711878058094672417845119989955946198644718029 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352403592456808273380386571084403366182244111568387118711878058094672417845119989955946198644718029 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH2)) = q11EdgeS005G029082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G029082TAtanDown ^ 2) 1 4 q11EdgeS005G029082TAtanH2 q11EdgeS005G029082TAtanH1
    q11EdgeS005G029082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_64594a55559d802e : q11EdgeS005G029082TAtanH0 = N3.frac (1278144641643584839851911475524976300472870626591373242784375490261047094944327128284458760622429651101600601260927153079979) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanH0_exact : hsum (-q11EdgeS005G029082TAtanDown ^ 2) 0 6 = q11EdgeS005G029082TAtanH0 := by
  have hBridge1 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (-195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082TAtanH1 = N3.frac (352403592456808273380386571084403366182244111568387118711878058094672417845119989955946198644718029) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6390c750e5854170
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-195934465234984162729 : Int) * (352403592456808273380386571084403366182244111568387118711878058094672417845119989955946198644718029 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-69048009434912027768514616514577320333740859092396066800891226573477954009263057215689251238575459171468865582856141141 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH1) = N3.frac (-69048009434912027768514616514577320333740859092396066800891226573477954009263057215689251238575459171468865582856141141) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-69048009434912027768514616514577320333740859092396066800891226573477954009263057215689251238575459171468865582856141141 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278144641643584839851911475524976300472870626591373242784375490261047094944327128284458760622429651101600601260927153079979 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH1)) = N3.frac (1278144641643584839851911475524976300472870626591373242784375490261047094944327128284458760622429651101600601260927153079979) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082TAtanH0 = N3.frac (1278144641643584839851911475524976300472870626591373242784375490261047094944327128284458760622429651101600601260927153079979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64594a55559d802e
  have hInt23 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (1278144641643584839851911475524976300472870626591373242784375490261047094944327128284458760622429651101600601260927153079979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278144641643584839851911475524976300472870626591373242784375490261047094944327128284458760622429651101600601260927153079979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G029082TAtanDown ^ 2)) * q11EdgeS005G029082TAtanH1)) = q11EdgeS005G029082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G029082TAtanDown ^ 2) 0 5 q11EdgeS005G029082TAtanH1 q11EdgeS005G029082TAtanH0
    q11EdgeS005G029082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G029082TAtanP0_exact : (q11EdgeS005G029082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G029082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_12bb0a2edbc26331 : q11EdgeS005G029082TAtanP1 = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanP1_exact : (q11EdgeS005G029082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082TAtanP1 := by
  have hBridge1 : q11EdgeS005G029082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge9 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (195934465234984162729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G029082TAtanP0 * (q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G029082TAtanP1 = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12bb0a2edbc26331
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195934465234984162729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (195934465234984162729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082TAtanP0 * (q11EdgeS005G029082TAtanDown ^ 2)) = q11EdgeS005G029082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082TAtanDown ^ 2) 0 q11EdgeS005G029082TAtanP0 q11EdgeS005G029082TAtanP1 q11EdgeS005G029082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_69116a05e3755e92 : q11EdgeS005G029082TAtanP2 = N3.frac (38390314666919217470776666703449152727441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanP2_exact : (q11EdgeS005G029082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082TAtanP2 := by
  have hBridge1 : q11EdgeS005G029082TAtanP1 = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12bb0a2edbc26331
  have hBridge2 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge9 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (195934465234984162729 : Int) * (195934465234984162729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (38390314666919217470776666703449152727441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G029082TAtanP1 * (q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (38390314666919217470776666703449152727441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G029082TAtanP2 = N3.frac (38390314666919217470776666703449152727441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69116a05e3755e92
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38390314666919217470776666703449152727441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (38390314666919217470776666703449152727441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082TAtanP1 * (q11EdgeS005G029082TAtanDown ^ 2)) = q11EdgeS005G029082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082TAtanDown ^ 2) 1 q11EdgeS005G029082TAtanP1 q11EdgeS005G029082TAtanP2 q11EdgeS005G029082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_1086f1dd93b6fbd6 : q11EdgeS005G029082TAtanP3 = N3.frac (7521985774465586022264140156273947445013934844147170127746489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanP3_exact : (q11EdgeS005G029082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082TAtanP3 := by
  have hBridge1 : q11EdgeS005G029082TAtanP2 = N3.frac (38390314666919217470776666703449152727441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69116a05e3755e92
  have hBridge2 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge9 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (38390314666919217470776666703449152727441 : Int) * (195934465234984162729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7521985774465586022264140156273947445013934844147170127746489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G029082TAtanP2 * (q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (7521985774465586022264140156273947445013934844147170127746489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G029082TAtanP3 = N3.frac (7521985774465586022264140156273947445013934844147170127746489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1086f1dd93b6fbd6
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7521985774465586022264140156273947445013934844147170127746489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7521985774465586022264140156273947445013934844147170127746489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082TAtanP2 * (q11EdgeS005G029082TAtanDown ^ 2)) = q11EdgeS005G029082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082TAtanDown ^ 2) 2 q11EdgeS005G029082TAtanP2 q11EdgeS005G029082TAtanP3 q11EdgeS005G029082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_654bd23a33ae4af2 : q11EdgeS005G029082TAtanP4 = N3.frac (1473816260225072787456046749070616813580062997955182405333671856366613689234408481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanP4_exact : (q11EdgeS005G029082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082TAtanP4 := by
  have hBridge1 : q11EdgeS005G029082TAtanP3 = N3.frac (7521985774465586022264140156273947445013934844147170127746489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1086f1dd93b6fbd6
  have hBridge2 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge9 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (7521985774465586022264140156273947445013934844147170127746489 : Int) * (195934465234984162729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1473816260225072787456046749070616813580062997955182405333671856366613689234408481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G029082TAtanP3 * (q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (1473816260225072787456046749070616813580062997955182405333671856366613689234408481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G029082TAtanP4 = N3.frac (1473816260225072787456046749070616813580062997955182405333671856366613689234408481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_654bd23a33ae4af2
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1473816260225072787456046749070616813580062997955182405333671856366613689234408481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1473816260225072787456046749070616813580062997955182405333671856366613689234408481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082TAtanP3 * (q11EdgeS005G029082TAtanDown ^ 2)) = q11EdgeS005G029082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082TAtanDown ^ 2) 3 q11EdgeS005G029082TAtanP3 q11EdgeS005G029082TAtanP4 q11EdgeS005G029082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d26625772a9f42c : q11EdgeS005G029082TAtanP5 = N3.frac (288771400801823896121633944847581871807455629005345739148038318246554482101359951149934942925361704649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanP5_exact : (q11EdgeS005G029082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082TAtanP5 := by
  have hBridge1 : q11EdgeS005G029082TAtanP4 = N3.frac (1473816260225072787456046749070616813580062997955182405333671856366613689234408481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_654bd23a33ae4af2
  have hBridge2 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge9 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1473816260225072787456046749070616813580062997955182405333671856366613689234408481 : Int) * (195934465234984162729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (288771400801823896121633944847581871807455629005345739148038318246554482101359951149934942925361704649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G029082TAtanP4 * (q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (288771400801823896121633944847581871807455629005345739148038318246554482101359951149934942925361704649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G029082TAtanP5 = N3.frac (288771400801823896121633944847581871807455629005345739148038318246554482101359951149934942925361704649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d26625772a9f42c
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288771400801823896121633944847581871807455629005345739148038318246554482101359951149934942925361704649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (288771400801823896121633944847581871807455629005345739148038318246554482101359951149934942925361704649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082TAtanP4 * (q11EdgeS005G029082TAtanDown ^ 2)) = q11EdgeS005G029082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082TAtanDown ^ 2) 4 q11EdgeS005G029082TAtanP4 q11EdgeS005G029082TAtanP5 q11EdgeS005G029082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_2c71b611bbfeb2d5 : q11EdgeS005G029082TAtanP6 = N3.frac (56580269991262641948304989395797283469726791347354470421639659264007812539857886166658922460106083838026349891425451827121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanP6_exact : (q11EdgeS005G029082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082TAtanP6 := by
  have hBridge1 : q11EdgeS005G029082TAtanP5 = N3.frac (288771400801823896121633944847581871807455629005345739148038318246554482101359951149934942925361704649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d26625772a9f42c
  have hBridge2 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13997659277 : Int) * (13997659277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (195934465234984162729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G029082TAtanDown ^ 2) = (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanDown) := pow_two q11EdgeS005G029082TAtanDown
  have hBridge9 : (q11EdgeS005G029082TAtanDown ^ 2) = N3.frac (195934465234984162729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (288771400801823896121633944847581871807455629005345739148038318246554482101359951149934942925361704649 : Int) * (195934465234984162729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (56580269991262641948304989395797283469726791347354470421639659264007812539857886166658922460106083838026349891425451827121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G029082TAtanP5 * (q11EdgeS005G029082TAtanDown ^ 2)) = N3.frac (56580269991262641948304989395797283469726791347354470421639659264007812539857886166658922460106083838026349891425451827121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G029082TAtanP6 = N3.frac (56580269991262641948304989395797283469726791347354470421639659264007812539857886166658922460106083838026349891425451827121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2c71b611bbfeb2d5
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56580269991262641948304989395797283469726791347354470421639659264007812539857886166658922460106083838026349891425451827121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (56580269991262641948304989395797283469726791347354470421639659264007812539857886166658922460106083838026349891425451827121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082TAtanP5 * (q11EdgeS005G029082TAtanDown ^ 2)) = q11EdgeS005G029082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082TAtanDown ^ 2) 5 q11EdgeS005G029082TAtanP5 q11EdgeS005G029082TAtanP6 q11EdgeS005G029082TAtanP5_exact hBridge19
def q11EdgeS005G029082TAtanSeries : QI := ⟨((281176115682887865738182521794228252408025219420325070238277919418384606375192386853639865373445175044987615965333894860443252141295482325552539252985356211789 : Rat) / (6435 * 2 ^ 520)), ((281176115702976317659466715874596557560350965706299648340112082479933144562617635830558324617289249846687023519549109004520474854036598926873095967628526496179 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G029082TAtanShifted : QI := ⟨((542844679193149986265548474631379109441679007505522653669782921908069049185319328532814579512650908374686125083999852874788096221809418931947422952194152299910991419439866557 : Rat) / (613689422607421875 * 2 ^ 520)), ((542844679195065770335130380666164263657323298231999641838018984837028963249428999299337695589025724458318411045329472683495917541060030802025456085455007677806719899974737219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G029082TAtanPositive : QI := ⟨((2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G029082TAtanValue : QI := ⟨((1443755034377 : Rat) / 1099511627776), ((1443755034379 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a81d8b33594090b5 : q11EdgeS005G029082TAtanSeries.lo = N3.frac (281176115682887865738182521794228252408025219420325070238277919418384606375192386853639865373445175044987615965333894860443252141295482325552539252985356211789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_8436b822820bc29b : q11EdgeS005G029082TAtanSeries.hi = N3.frac (281176115702976317659466715874596557560350965706299648340112082479933144562617635830558324617289249846687023519549109004520474854036598926873095967628526496179) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G029082TAtanSeries_exact : atser q11EdgeS005G029082TAtanRatio = q11EdgeS005G029082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G029082TAtanRatio q11EdgeS005G029082TAtanDown q11EdgeS005G029082TAtanUp q11EdgeS005G029082TAtanH0 q11EdgeS005G029082TAtanP6 q11EdgeS005G029082TAtanSeries
    q11EdgeS005G029082TAtanDown_exact q11EdgeS005G029082TAtanUp_exact q11EdgeS005G029082TAtanH0_exact q11EdgeS005G029082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G029082TAtanSeries.lo = N3.frac (281176115682887865738182521794228252408025219420325070238277919418384606375192386853639865373445175044987615965333894860443252141295482325552539252985356211789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a81d8b33594090b5
      have hBridge3 : q11EdgeS005G029082TAtanSeries.hi = N3.frac (281176115702976317659466715874596557560350965706299648340112082479933144562617635830558324617289249846687023519549109004520474854036598926873095967628526496179) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8436b822820bc29b
      have hBridge4 : q11EdgeS005G029082TAtanDown = N3.frac (13997659277) (1099511627776) := by simp only [q11EdgeS005G029082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G029082TAtanUp = N3.frac (6998829639) (549755813888) := by simp only [q11EdgeS005G029082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G029082TAtanH0 = N3.frac (1278144641643584839851911475524976300472870626591373242784375490261047094944327128284458760622429651101600601260927153079979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64594a55559d802e
      have hBridge7 : q11EdgeS005G029082TAtanP6 = N3.frac (56580269991262641948304989395797283469726791347354470421639659264007812539857886166658922460106083838026349891425451827121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2c71b611bbfeb2d5
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (13997659277 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt15 : (13997659277 : Int) * (1278144641643584839851911475524976300472870626591373242784375490261047094944327128284458760622429651101600601260927153079979 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (17891033200450165861089667971564942957519217013127538560030286891903969020281360425753723265550474700022192925788794861931167172315183 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanH0) = N3.frac (17891033200450165861089667971564942957519217013127538560030286891903969020281360425753723265550474700022192925788794861931167172315183) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (13997659277 : Int) * (56580269991262641948304989395797283469726791347354470421639659264007812539857886166658922460106083838026349891425451827121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (791991341138362229011220689241468469771419969558739632304886478047957949399018672562343234068527586839489301928159418521816865851517 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanP6) = N3.frac (791991341138362229011220689241468469771419969558739632304886478047957949399018672562343234068527586839489301928159418521816865851517) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (791991341138362229011220689241468469771419969558739632304886478047957949399018672562343234068527586839489301928159418521816865851517 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (791991341138362229011220689241468469771419969558739632304886478047957949399018672562343234068527586839489301928159418521816865851517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (791991341138362229011220689241468469771419969558739632304886478047957949399018672562343234068527586839489301928159418521816865851517) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt35 : ((17891033200450165861089667971564942957519217013127538560030286891903969020281360425753723265550474700022192925788794861931167172315183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (791991341138362229011220689241468469771419969558739632304886478047957949399018672562343234068527586839489301928159418521816865851517 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (281176115682887865738182521794228252408025219420325070238277919418384606375192386853639865373445175044987615965333894860443252141295482325552539252985356211789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanH0) - ((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (281176115682887865738182521794228252408025219420325070238277919418384606375192386853639865373445175044987615965333894860443252141295482325552539252985356211789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt40 : ((17891033200450165861089667971564942957519217013127538560030286891903969020281360425753723265550474700022192925788794861931167172315183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (791991341138362229011220689241468469771419969558739632304886478047957949399018672562343234068527586839489301928159418521816865851517 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (281176115682887865738183305865655979386631940528807419292062993124154469527428368691253132851815080073473452685135622702754223235704391203376875851682549213619 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanH0) + ((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (281176115682887865738183305865655979386631940528807419292062993124154469527428368691253132851815080073473452685135622702754223235704391203376875851682549213619) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((6998829639 : Int) * 1099511627776 - (13997659277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G029082TAtanUp - q11EdgeS005G029082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt50 : ((281176115682887865738183305865655979386631940528807419292062993124154469527428368691253132851815080073473452685135622702754223235704391203376875851682549213619 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (281176115702976317659466715874596557560350965706299648340112082479933144562617635830558324617289249846687023519549109004520474854036598926873095967628526496179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanH0) + ((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G029082TAtanUp - q11EdgeS005G029082TAtanDown)) = N3.frac (281176115702976317659466715874596557560350965706299648340112082479933144562617635830558324617289249846687023519549109004520474854036598926873095967628526496179) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt54 : (281176115682887865738182521794228252408025219420325070238277919418384606375192386853639865373445175044987615965333894860443252141295482325552539252985356211789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (281176115682887865738182521794228252408025219420325070238277919418384606375192386853639865373445175044987615965333894860443252141295482325552539252985356211789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanH0) - ((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G029082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt58 : (281176115702976317659466715874596557560350965706299648340112082479933144562617635830558324617289249846687023519549109004520474854036598926873095967628526496179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (281176115702976317659466715874596557560350965706299648340112082479933144562617635830558324617289249846687023519549109004520474854036598926873095967628526496179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanH0) + ((q11EdgeS005G029082TAtanDown * q11EdgeS005G029082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G029082TAtanUp - q11EdgeS005G029082TAtanDown)) = q11EdgeS005G029082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_fdc9dda186a791b4 : q11EdgeS005G029082TAtanShifted.lo = N3.frac (542844679193149986265548474631379109441679007505522653669782921908069049185319328532814579512650908374686125083999852874788096221809418931947422952194152299910991419439866557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_8e54b7f4eb53c9ea : q11EdgeS005G029082TAtanShifted.hi = N3.frac (542844679195065770335130380666164263657323298231999641838018984837028963249428999299337695589025724458318411045329472683495917541060030802025456085455007677806719899974737219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G029082TAtanShifted_exact : atanS q11EdgeS005G029082TAtanReduced = q11EdgeS005G029082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G029082TAtanReduced q11EdgeS005G029082TAtanRatio q11EdgeS005G029082TAtanIndex q11EdgeS005G029082TAtanSeries q11EdgeS005G029082TAtanShifted
    q11EdgeS005G029082TAtanIndex_exact q11EdgeS005G029082TAtanRatio_exact q11EdgeS005G029082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G029082TAtanShifted.lo = N3.frac (542844679193149986265548474631379109441679007505522653669782921908069049185319328532814579512650908374686125083999852874788096221809418931947422952194152299910991419439866557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdc9dda186a791b4
      have hBridge3 : q11EdgeS005G029082TAtanShifted.hi = N3.frac (542844679195065770335130380666164263657323298231999641838018984837028963249428999299337695589025724458318411045329472683495917541060030802025456085455007677806719899974737219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e54b7f4eb53c9ea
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
      have hBridge22 : q11EdgeS005G029082TAtanSeries.lo = N3.frac (281176115682887865738182521794228252408025219420325070238277919418384606375192386853639865373445175044987615965333894860443252141295482325552539252985356211789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a81d8b33594090b5
      have hBridge23 : q11EdgeS005G029082TAtanSeries.hi = N3.frac (281176115702976317659466715874596557560350965706299648340112082479933144562617635830558324617289249846687023519549109004520474854036598926873095967628526496179) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8436b822820bc29b
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt27 : ((61244665781716038543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (281176115682887865738182521794228252408025219420325070238277919418384606375192386853639865373445175044987615965333894860443252141295482325552539252985356211789 : Int) * 250000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (542844679193149986265548474631379109441679007505522653669782921908069049185319328532814579512650908374686125083999852874788096221809418931947422952194152299910991419439866557 : Int) * 250000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G029082TAtanSeries.lo) = N3.frac (542844679193149986265548474631379109441679007505522653669782921908069049185319328532814579512650908374686125083999852874788096221809418931947422952194152299910991419439866557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt32 : ((122489331563432077087 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (281176115702976317659466715874596557560350965706299648340112082479933144562617635830558324617289249846687023519549109004520474854036598926873095967628526496179 : Int) * 500000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (542844679195065770335130380666164263657323298231999641838018984837028963249428999299337695589025724458318411045329472683495917541060030802025456085455007677806719899974737219 : Int) * 500000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G029082TAtanSeries.hi) = N3.frac (542844679195065770335130380666164263657323298231999641838018984837028963249428999299337695589025724458318411045329472683495917541060030802025456085455007677806719899974737219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt35 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt36 : (542844679193149986265548474631379109441679007505522653669782921908069049185319328532814579512650908374686125083999852874788096221809418931947422952194152299910991419439866557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (542844679193149986265548474631379109441679007505522653669782921908069049185319328532814579512650908374686125083999852874788096221809418931947422952194152299910991419439866557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G029082TAtanSeries.lo) = q11EdgeS005G029082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt39 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt40 : (542844679195065770335130380666164263657323298231999641838018984837028963249428999299337695589025724458318411045329472683495917541060030802025456085455007677806719899974737219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (542844679195065770335130380666164263657323298231999641838018984837028963249428999299337695589025724458318411045329472683495917541060030802025456085455007677806719899974737219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G029082TAtanSeries.hi) = q11EdgeS005G029082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G029082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_885687200d9de3e3 : q11EdgeS005G029082TAtanPositive.lo = N3.frac (2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c8bb0df9fae74e3 : q11EdgeS005G029082TAtanPositive.hi = N3.frac (2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082TAtanPositive_exact : atanP q11EdgeS005G029082TAtanMagnitude = q11EdgeS005G029082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082TAtanMagnitude q11EdgeS005G029082TAtanReduced q11EdgeS005G029082TAtanShifted q11EdgeS005G029082TAtanPositive q11EdgeS005G029082TAtanReduced_exact q11EdgeS005G029082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G029082TAtanMagnitude = N3.frac (18970317) (5000000) := by simp only [q11EdgeS005G029082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082TAtanShifted.lo = N3.frac (542844679193149986265548474631379109441679007505522653669782921908069049185319328532814579512650908374686125083999852874788096221809418931947422952194152299910991419439866557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdc9dda186a791b4
  have hBridge3 : q11EdgeS005G029082TAtanShifted.hi = N3.frac (542844679195065770335130380666164263657323298231999641838018984837028963249428999299337695589025724458318411045329472683495917541060030802025456085455007677806719899974737219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e54b7f4eb53c9ea
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 5000000 < (18970317 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (542844679195065770335130380666164263657323298231999641838018984837028963249428999299337695589025724458318411045329472683495917541060030802025456085455007677806719899974737219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082TAtanShifted.hi) = N3.frac (2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (542844679193149986265548474631379109441679007505522653669782921908069049185319328532814579512650908374686125083999852874788096221809418931947422952194152299910991419439866557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082TAtanShifted.lo) = N3.frac (2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082TAtanPositive.lo = N3.frac (2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_885687200d9de3e3
  have hBridge46 : q11EdgeS005G029082TAtanPositive.hi = N3.frac (2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c8bb0df9fae74e3
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082TAtanShifted.hi) = q11EdgeS005G029082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082TAtanShifted.lo) = q11EdgeS005G029082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082TAtanValue_exact : atanI q11LiteralS005G029082T = q11EdgeS005G029082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G029082T q11EdgeS005G029082TAtanMagnitude q11EdgeS005G029082TAtanPositive q11EdgeS005G029082TAtanValue q11EdgeS005G029082TAtanMagnitude_exact q11EdgeS005G029082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G029082T = N3.frac (18970317) (5000000) := by simp only [q11LiteralS005G029082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082TAtanPositive.lo = N3.frac (2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_885687200d9de3e3
  have hBridge3 : q11EdgeS005G029082TAtanPositive.hi = N3.frac (2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c8bb0df9fae74e3
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 5000000 ≤ (18970317 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G029082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt10 : (1443755034377 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 810116588521706253703534716775559637654694180809761558330363721801287795944675485732664278351923390467956210402881555937769782621373480203072375996746198410422456737842855936 rfl
  have hInt11 : (2765922889156433791089579423314606944475452818043989866431664204687630630205528379644748868368101040039778278382935255089393970381758839970417939911489984342691125776046121661 : Int) * 1099511627776 < ((1443755034377 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1296310267659461039649952853133000416796714975818950633702134273568574302041732590334720026059795934658639370833203349756661521965903770226744531507017257589577543262157144063 rfl
  have hBridge12 : (rdn q11EdgeS005G029082TAtanPositive.lo) = N3.frac (1443755034377) 1099511627776 := root129_rdn_cert (1443755034377 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : ((1443755034379 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 810116604734074219567537226303568323256697171574775838453284503315070266544410347380358121348574879342218960626243432125817283834719945092202419264746691716188161206206332927 rfl
  have hInt15 : (2765922889158349575169693463630297935157864546620009654872157313399734105229800540388121294934407896503747485866323471523734769607189876368968129567687225972735938794099809603 : Int) * 1099511627776 ≤ (1443755034379 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1296310251447093073785950343604991731194711985053936353579213492054791831441997728687026183063144445784376620609841473568614020752557305337614488239016764283811838793793667072 rfl
  have hBridge16 : (rup q11EdgeS005G029082TAtanPositive.hi) = N3.frac (1443755034379) 1099511627776 := root129_rup_cert (1443755034379 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G029082TAtanValue.lo = N3.frac (1443755034377) (1099511627776) := by simp only [q11EdgeS005G029082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G029082TAtanValue.hi = N3.frac (1443755034379) (1099511627776) := by simp only [q11EdgeS005G029082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1443755034377 : Int) * 1099511627776 = (1443755034377 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G029082TAtanPositive.lo) = q11EdgeS005G029082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1443755034379 : Int) * 1099511627776 = (1443755034379 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G029082TAtanPositive.hi) = q11EdgeS005G029082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G029082T : QI := ⟨((1443755034377 : Rat) / 549755813888), ((1443755034379 : Rat) / 549755813888)⟩
theorem q11EdgeS005G029082T_exact : smul 2 (atanI q11LiteralS005G029082T) = q11EdgeS005G029082T := by
  exact q11TFromAtan082_exact q11LiteralS005G029082T q11EdgeS005G029082TAtanValue q11EdgeS005G029082T q11EdgeS005G029082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G029082TAtanValue.lo = N3.frac (1443755034377) (1099511627776) := by simp only [q11EdgeS005G029082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G029082TAtanValue.hi = N3.frac (1443755034379) (1099511627776) := by simp only [q11EdgeS005G029082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G029082T.lo = N3.frac (1443755034377) (549755813888) := by simp only [q11EdgeS005G029082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G029082T.hi = N3.frac (1443755034379) (549755813888) := by simp only [q11EdgeS005G029082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1443755034377 : Int) * (549755813888 : Int) = (1443755034377 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G029082TAtanValue.lo) = N3.frac (1443755034377) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1443755034377 : Int) * 549755813888 = (1443755034377 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G029082TAtanValue.lo) = q11EdgeS005G029082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1443755034379 : Int) * (549755813888 : Int) = (1443755034379 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G029082TAtanValue.hi) = N3.frac (1443755034379) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1443755034379 : Int) * 549755813888 = (1443755034379 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G029082TAtanValue.hi) = q11EdgeS005G029082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
