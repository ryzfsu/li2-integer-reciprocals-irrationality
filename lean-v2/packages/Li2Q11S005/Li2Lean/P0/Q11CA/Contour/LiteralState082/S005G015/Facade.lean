/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.Edges08_08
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

def q11EdgeS005G015082PE : List EV := [q11EdgeS005G015082P00, q11EdgeS005G015082P01, q11EdgeS005G015082P02, q11EdgeS005G015082P03, q11EdgeS005G015082P04, q11EdgeS005G015082P05, q11EdgeS005G015082P06, q11EdgeS005G015082P07, q11EdgeS005G015082P08]
def q11EdgeS005G015082FE : List EV := [q11EdgeS005G015082F00, q11EdgeS005G015082F01, q11EdgeS005G015082F02, q11EdgeS005G015082F03, q11EdgeS005G015082F04]
theorem q11EdgeS005G015082PE_exact : q11PEdges q11EdgeS005G015082X q11EdgeS005G015082Y = q11EdgeS005G015082PE := by
  change [edge (q11EdgeS005G015082X - pinnedEdge 0) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X - pinnedEdge 1) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X - pinnedEdge 2) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X - pinnedEdge 3) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X - pinnedEdge 4) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X - pinnedEdge 5) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X - pinnedEdge 6) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X - pinnedEdge 7) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X - pinnedEdge 8) q11EdgeS005G015082Y] = q11EdgeS005G015082PE
  rw [q11EdgeS005G015082P00_exact, q11EdgeS005G015082P01_exact, q11EdgeS005G015082P02_exact, q11EdgeS005G015082P03_exact, q11EdgeS005G015082P04_exact, q11EdgeS005G015082P05_exact, q11EdgeS005G015082P06_exact, q11EdgeS005G015082P07_exact, q11EdgeS005G015082P08_exact]
  rfl
theorem q11EdgeS005G015082FE_exact : q11FEdges q11EdgeS005G015082X q11EdgeS005G015082Y = q11EdgeS005G015082FE := by
  change [edge (q11EdgeS005G015082X + frequencyEdge 0) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X + frequencyEdge 1) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X + frequencyEdge 2) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X + frequencyEdge 3) q11EdgeS005G015082Y, edge (q11EdgeS005G015082X + frequencyEdge 4) q11EdgeS005G015082Y] = q11EdgeS005G015082FE
  rw [q11EdgeS005G015082F00_exact, q11EdgeS005G015082F01_exact, q11EdgeS005G015082F02_exact, q11EdgeS005G015082F03_exact, q11EdgeS005G015082F04_exact]
  rfl
def q11EdgeS005G015082W : QI := ⟨((-188082545236881771041836957655451097316891438691 : Rat) / 52420202798672972349440000000000000000000000000), ((-23510318130226027870519542066434454964438663463 : Rat) / 6552525349834121543680000000000000000000000000)⟩
def q11EdgeS005G015082D : QI := ⟨((4076939842366520200763983277388790414636589 : Rat) / 1341957191646028092145664000000000000000000), ((4076939854473398759333255022650185835597981 : Rat) / 1341957191646028092145664000000000000000000)⟩
theorem q11EdgeS005G015082WCore_exact : q11WIcore q11EdgeS005G015082X q11EdgeS005G015082PE q11EdgeS005G015082FE q11EdgeS005G015082E0 q11EdgeS005G015082E2 q11LiteralS005G015082FS48 = q11EdgeS005G015082W := by
  exact q11WICore082_exact q11EdgeS005G015082X q11EdgeS005G015082PE q11EdgeS005G015082FE q11EdgeS005G015082E0 q11EdgeS005G015082E2 q11LiteralS005G015082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G015082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G015082X = (Li2Lean.P0.Q11Data.N3.frac (260912745932037529) (390560945858605000)) := by unfold q11EdgeS005G015082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G015082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (41586863941) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (41586863949) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G015082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25233709089) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6308427273) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G015082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12959820179) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6479910091) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G015082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (392347953) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (784695907) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G015082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3019829167) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-6039658331) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G015082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-16436406867) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1027275429) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G015082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14908618695) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-29817237387) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G015082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-47730319755) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-47730319175) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G015082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-35715915039) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-35715915025) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G015082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (280412187657) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (140206093831) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G015082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (513600198299) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (513600198381) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G015082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2183931645549) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1091965823399) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G015082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3655025053345) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (456878131669) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G015082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5375347332001) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5375347332011) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G015082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5726618805) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (91625900885) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G015082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-370025626675) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-185012813283) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G015082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-59106978851) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-118213957663) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G015082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((41586863941 : Int) * (549755813888) - (-35715915025) * (1099511627776)) * (1099511627776) = (113018693991) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (41586863941) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-35715915025) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (113018693991) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((41586863949 : Int) * (549755813888) - (-35715915039) * (1099511627776)) * (1099511627776) = (113018694027) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (41586863949) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-35715915039) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (113018694027) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (113018693991) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (113018694027) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((5726618805 : Int) * (549755813888) - (-185012813283) * (68719476736)) * (549755813888) = (230825763723) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (5726618805) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-185012813283) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (230825763723) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((91625900885 : Int) * (1099511627776) - (-370025626675) * (1099511627776)) * (137438953472) = (57706440945) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (91625900885) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-370025626675) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (57706440945) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082E0.g q11EdgeS005G015082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (230825763723) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (57706440945) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((113018693991 : Int) * (549755813888) + (230825763723) * (1099511627776)) * (1099511627776) = (574670221437) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (113018693991) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (230825763723) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (574670221437) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((113018694027 : Int) * (137438953472) + (57706440945) * (1099511627776)) * (1099511627776) = (574670221587) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (113018694027) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (57706440945) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (574670221587) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082E0.g q11EdgeS005G015082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (574670221437) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (574670221587) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (204766417182316298240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((260912745932037529 : Int) * (1257187716482548928405104471)) * (204766417182316298240000000000000000000000000) = (328016299259489718266531754392674377137692159) * (390560945858605000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (260912745932037529) (390560945858605000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (328016299259489718266531754392674377137692159) (204766417182316298240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (25595802147789537280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((260912745932037529 : Int) * (157148464642155793327314923)) * (25595802147789537280000000000000000000000000) = (41002037428788577425901174885218924037745267) * (390560945858605000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (260912745932037529) (390560945858605000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41002037428788577425901174885218924037745267) (25595802147789537280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (390560945858605000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (390560945858605000) ≤ (260912745932037529) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (260912745932037529) (390560945858605000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G015082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (328016299259489718266531754392674377137692159) (204766417182316298240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41002037428788577425901174885218924037745267) (25595802147789537280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0109 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((280412187657 : Int) * (1099511627776) - (91625900885) * (1099511627776)) * (274877906944) = (47196571693) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (280412187657) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (91625900885) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (47196571693) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((140206093831 : Int) * (68719476736) - (5726618805) * (549755813888)) * (549755813888) = (94393143391) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (140206093831) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (5726618805) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (94393143391) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F00.g q11EdgeS005G015082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (47196571693) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (94393143391) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (204766417182316298240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (204766417182316298240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((328016299259489718266531754392674377137692159 : Int) * (274877906944) + (47196571693) * (204766417182316298240000000000000000000000000)) * (204766417182316298240000000000000000000000000) = (363174719215127730815871554273655822450192159) * (204766417182316298240000000000000000000000000) * (274877906944) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (328016299259489718266531754392674377137692159) (204766417182316298240000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (47196571693) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (363174719215127730815871554273655822450192159) (204766417182316298240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (25595802147789537280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (25595802147789537280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((41002037428788577425901174885218924037745267 : Int) * (549755813888) + (94393143391) * (25595802147789537280000000000000000000000000)) * (25595802147789537280000000000000000000000000) = (45396839923476121458979077083056753627589017) * (25595802147789537280000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (41002037428788577425901174885218924037745267) (25595802147789537280000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (94393143391) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (45396839923476121458979077083056753627589017) (25595802147789537280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G015082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F00.g q11EdgeS005G015082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (363174719215127730815871554273655822450192159) (204766417182316298240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (45396839923476121458979077083056753627589017) (25595802147789537280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (204766417182316298240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (204766417182316298240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((363174719215127730815871554273655822450192159 : Int) * (2000000000000000000000) + (1693147180559945309417) * (204766417182316298240000000000000000000000000)) * (204766417182316298240000000000000000000000000) = (536524560177927921346100338333035248713232159) * (204766417182316298240000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (363174719215127730815871554273655822450192159) (204766417182316298240000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (536524560177927921346100338333035248713232159) (204766417182316298240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (25595802147789537280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (25595802147789537280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((45396839923476121458979077083056753627589017 : Int) * (1000000000000000000000) + (846573590279972654709) * (25595802147789537280000000000000000000000000)) * (25595802147789537280000000000000000000000000) = (67065570043826145275270472991553076679109017) * (25595802147789537280000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (45396839923476121458979077083056753627589017) (25595802147789537280000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (67065570043826145275270472991553076679109017) (25595802147789537280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G015082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F00.g q11EdgeS005G015082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (536524560177927921346100338333035248713232159) (204766417182316298240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (67065570043826145275270472991553076679109017) (25595802147789537280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((41586863941 : Int) * (274877906944) - (6308427273) * (1099511627776)) * (1099511627776) = (16353154849) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (41586863941) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (6308427273) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (16353154849) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((41586863949 : Int) * (1099511627776) - (25233709089) * (1099511627776)) * (274877906944) = (4088288715) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (41586863949) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (25233709089) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4088288715) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16353154849) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4088288715) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (16353154849)) * (103079215104000000000000) = (114472083943) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (16353154849) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (114472083943) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (4088288715)) * (1717986918400000000000) = (1907868067) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4088288715) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1907868067) (1717986918400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (114472083943) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1907868067) (1717986918400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((25233709089 : Int) * (549755813888) - (6479910091) * (1099511627776)) * (1099511627776) = (12273888907) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (25233709089) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (6479910091) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (12273888907) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((6308427273 : Int) * (1099511627776) - (12959820179) * (274877906944)) * (1099511627776) = (12273888913) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (6308427273) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (12959820179) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12273888913) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12273888907) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (12273888913) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (12273888907)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (12273888907) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (12273888913)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (12273888913) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0273 : ((12959820179 : Int) * (274877906944) - (784695907) * (1099511627776)) * (1099511627776) = (9821036551) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (12959820179) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (784695907) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (9821036551) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((6479910091 : Int) * (137438953472) - (392347953) * (549755813888)) * (549755813888) = (4910518279) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (6479910091) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (392347953) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (4910518279) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9821036551) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4910518279) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (9821036551)) * (16492674416640000000000) = (42310068976304653403) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (9821036551) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (42310068976304653403) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (4910518279)) * (8246337208320000000000) = (21155034503230698587) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (4910518279) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (21155034503230698587) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (42310068976304653403) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (21155034503230698587) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((392347953 : Int) * (1099511627776) - (-6039658331) * (137438953472)) * (1099511627776) = (9178441955) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (392347953) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-6039658331) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9178441955) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((784695907 : Int) * (549755813888) - (-3019829167) * (274877906944)) * (549755813888) = (4589220981) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (784695907) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-3019829167) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (4589220981) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9178441955) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4589220981) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (9178441955)) * (82463372083200000000000) = (379875766898472552839) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (9178441955) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (379875766898472552839) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (4589220981)) * (68719476736000000000000) = (316563139323489450983) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (4589220981) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (316563139323489450983) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (379875766898472552839) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (316563139323489450983) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((-3019829167 : Int) * (68719476736) - (-1027275429) * (549755813888)) * (549755813888) = (5198374265) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (-3019829167) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-1027275429) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (5198374265) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((-6039658331 : Int) * (1099511627776) - (-16436406867) * (1099511627776)) * (137438953472) = (1299593567) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (-6039658331) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-16436406867) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1299593567) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5198374265) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1299593567) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (5198374265)) * (824633720832000000000) = (5424070871321650961) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (5198374265) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5424070871321650961) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (1299593567)) * (1030792151040000000000) = (6780088593064876579) * (7500000000) * (137438953472) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1299593567) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (6780088593064876579) (1030792151040000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5424070871321650961) (824633720832000000000)), (Li2Lean.P0.Q11Data.N3.frac (6780088593064876579) (1030792151040000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0428 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((-16436406867 : Int) * (1099511627776) - (-29817237387) * (1099511627776)) * (137438953472) = (1672603815) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (-16436406867) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-29817237387) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1672603815) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((-1027275429 : Int) * (549755813888) - (-14908618695) * (68719476736)) * (549755813888) = (6690415263) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (-1027275429) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-14908618695) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (6690415263) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1672603815) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (6690415263) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (858993459200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (1672603815)) * (858993459200000000000) = (8966795770855796051) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1672603815) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (8966795770855796051) (858993459200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (6690415263)) * (17179869184000000000000) = (179335915497530622551) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6690415263) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (179335915497530622551) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8966795770855796051) (858993459200000000000)), (Li2Lean.P0.Q11Data.N3.frac (179335915497530622551) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((-14908618695 : Int) * (1099511627776) - (-47730319175) * (549755813888)) * (1099511627776) = (17913081785) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-14908618695) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-47730319175) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17913081785) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (2147483648 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-29817237387 : Int) * (1099511627776) - (-47730319755) * (1099511627776)) * (2147483648) = (34986489) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-29817237387) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-47730319755) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (34986489) (2147483648)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17913081785) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (34986489) (2147483648))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (17913081785)) * (20615843020800000000000) = (335870283465167383643) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (17913081785) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (335870283465167383643) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (2147483648 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (67108864000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (34986489)) * (67108864000000000000) = (1093327781238337837) * (93750000000) * (2147483648) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (34986489) (2147483648)) = (Li2Lean.P0.Q11Data.N3.frac (1093327781238337837) (67108864000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (335870283465167383643) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (1093327781238337837) (67108864000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-47730319755 : Int) * (549755813888) - (-35715915025) * (1099511627776)) * (1099511627776) = (23701510295) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-47730319755) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-35715915025) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (23701510295) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-47730319175 : Int) * (549755813888) - (-35715915039) * (1099511627776)) * (1099511627776) = (23701510903) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-47730319175) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-35715915039) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (23701510903) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P07.g q11EdgeS005G015082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23701510295) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (23701510903) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (23701510295)) * (20615843020800000000000) = (444403318026509697941) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (23701510295) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (444403318026509697941) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (23701510903)) * (103079215104000000000000) = (2222016647132548489097) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (23701510903) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2222016647132548489097) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P07.g q11EdgeS005G015082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (444403318026509697941) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (2222016647132548489097) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((513600198299 : Int) * (549755813888) - (140206093831) * (549755813888)) * (137438953472) = (93348526117) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (513600198299) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (140206093831) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (93348526117) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((513600198381 : Int) * (1099511627776) - (280412187657) * (549755813888)) * (1099511627776) = (746788209105) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (513600198381) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (280412187657) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (746788209105) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (93348526117) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (746788209105) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (93348526117)) * (25769803776000000000000) = (13620403239837693538547) * (187500000000) * (137438953472) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (93348526117) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (13620403239837693538547) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (746788209105)) * (13743895347200000000000) = (7264215062890679540137) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (746788209105) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7264215062890679540137) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13620403239837693538547) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7264215062890679540137) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((2183931645549 : Int) * (549755813888) - (513600198381) * (1099511627776)) * (1099511627776) = (1156731248787) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (2183931645549) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (513600198381) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1156731248787) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((1091965823399 : Int) * (549755813888) - (513600198299) * (549755813888)) * (137438953472) = (144591406275) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (1091965823399) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (513600198299) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (144591406275) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F02.g q11EdgeS005G015082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1156731248787) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (144591406275) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (1156731248787)) * (109951162777600000000000) = (25142659365902487624749) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1156731248787) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (25142659365902487624749) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (144591406275)) * (549755813888000000000) = (125713296983076966277) * (300000000000) * (137438953472) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (144591406275) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (125713296983076966277) (549755813888000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F02.g q11EdgeS005G015082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25142659365902487624749) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (125713296983076966277) (549755813888000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((3655025053345 : Int) * (549755813888) - (1091965823399) * (1099511627776)) * (1099511627776) = (1471093406547) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (3655025053345) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1091965823399) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1471093406547) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((456878131669 : Int) * (1099511627776) - (2183931645549) * (137438953472)) * (1099511627776) = (1471093407803) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (456878131669) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (2183931645549) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1471093407803) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F03.g q11EdgeS005G015082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1471093406547) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1471093407803) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1471093406547)) * (549755813888000000000000) = (3279329924293644822183) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1471093406547) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3279329924293644822183) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1471093407803)) * (549755813888000000000000) = (3279329927093493129967) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1471093407803) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3279329927093493129967) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F03.g q11EdgeS005G015082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3279329924293644822183) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3279329927093493129967) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((5375347332001 : Int) * (137438953472) - (456878131669) * (1099511627776)) * (1099511627776) = (1720322278649) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (5375347332001) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (456878131669) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1720322278649) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((5375347332011 : Int) * (1099511627776) - (3655025053345) * (1099511627776)) * (549755813888) = (860161139333) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (5375347332011) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3655025053345) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (860161139333) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F04.g q11EdgeS005G015082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1720322278649) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (860161139333) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1720322278649)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1720322278649) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (860161139333)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (860161139333) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F04.g q11EdgeS005G015082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (25595802147789537280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (99983602139802880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((574670221437 : Int) * (25595802147789537280000000000000000000000000) - (67065570043826145275270472991553076679109017) * (1099511627776)) * (99983602139802880000000000000000000000000) = (-209717501315100119050749763567338730886107) * (1099511627776) * (25595802147789537280000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (574670221437) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (67065570043826145275270472991553076679109017) (25595802147789537280000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-209717501315100119050749763567338730886107) (99983602139802880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (204766417182316298240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (204766417182316298240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((574670221587 : Int) * (204766417182316298240000000000000000000000000) - (536524560177927921346100338333035248713232159) * (1099511627776)) * (204766417182316298240000000000000000000000000) = (-429501442492708707230620804660702485041357159) * (1099511627776) * (204766417182316298240000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (574670221587) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (536524560177927921346100338333035248713232159) (204766417182316298240000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-429501442492708707230620804660702485041357159) (204766417182316298240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082E0.g q11EdgeS005G015082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G015082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F00.g q11EdgeS005G015082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-209717501315100119050749763567338730886107) (99983602139802880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-429501442492708707230620804660702485041357159) (204766417182316298240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (114472083943) * (1)) * (103079215104000000000000) = (114472083943) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (114472083943) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (114472083943) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (1717986918400000000000) + (1907868067) * (1)) * (1717986918400000000000) = (1907868067) * (1) * (1717986918400000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (1907868067) (1717986918400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1907868067) (1717986918400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (114472083943) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1907868067) (1717986918400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((114472083943 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (114472083943) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (114472083943) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (114472083943) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((1907868067 : Int) * (1) + (0) * (1717986918400000000000)) * (1717986918400000000000) = (1907868067) * (1717986918400000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (1907868067) (1717986918400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1907868067) (1717986918400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (114472083943) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1907868067) (1717986918400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((114472083943 : Int) * (16492674416640000000000) + (42310068976304653403) * (103079215104000000000000)) * (137438953472000000000000) = (352583908288501556949) * (103079215104000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (114472083943) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (42310068976304653403) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (352583908288501556949) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((1907868067 : Int) * (8246337208320000000000) + (21155034503230698587) * (1717986918400000000000)) * (41231686041600000000000) = (105775172561942326543) * (1717986918400000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (1907868067) (1717986918400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (21155034503230698587) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (105775172561942326543) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (352583908288501556949) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (105775172561942326543) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((352583908288501556949 : Int) * (82463372083200000000000) + (379875766898472552839) * (137438953472000000000000)) * (206158430208000000000000) = (1478565279678933717521) * (137438953472000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (352583908288501556949) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (379875766898472552839) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1478565279678933717521) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (805306368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((105775172561942326543 : Int) * (68719476736000000000000) + (316563139323489450983) * (41231686041600000000000)) * (805306368000000000000) = (5775645628047578069) * (41231686041600000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (105775172561942326543) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (316563139323489450983) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5775645628047578069) (805306368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1478565279678933717521) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5775645628047578069) (805306368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((1478565279678933717521 : Int) * (824633720832000000000) + (5424070871321650961) * (206158430208000000000000)) * (206158430208000000000000) = (2834582997509346457771) * (206158430208000000000000) * (824633720832000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (1478565279678933717521) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (5424070871321650961) (824633720832000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2834582997509346457771) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (805306368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((5775645628047578069 : Int) * (1030792151040000000000) + (6780088593064876579) * (805306368000000000000)) * (25769803776000000000000) = (354322874924144412683) * (805306368000000000000) * (1030792151040000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (5775645628047578069) (805306368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (6780088593064876579) (1030792151040000000000)) = (Li2Lean.P0.Q11Data.N3.frac (354322874924144412683) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2834582997509346457771) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (354322874924144412683) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (858993459200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((2834582997509346457771 : Int) * (858993459200000000000) + (8966795770855796051) * (206158430208000000000000)) * (206158430208000000000000) = (4986613982514737510011) * (206158430208000000000000) * (858993459200000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (2834582997509346457771) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (8966795770855796051) (858993459200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4986613982514737510011) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((354322874924144412683 : Int) * (17179869184000000000000) + (179335915497530622551) * (25769803776000000000000)) * (51539607552000000000000) = (1246653496340880693019) * (25769803776000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (354322874924144412683) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (179335915497530622551) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1246653496340880693019) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4986613982514737510011) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1246653496340880693019) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((4986613982514737510011 : Int) * (20615843020800000000000) + (335870283465167383643) * (206158430208000000000000)) * (68719476736000000000000) = (2781772272388803782147) * (206158430208000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (4986613982514737510011) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (335870283465167383643) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2781772272388803782147) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (67108864000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((1246653496340880693019 : Int) * (67108864000000000000) + (1093327781238337837) * (51539607552000000000000)) * (10307921510400000000000) = (417265846466384830367) * (51539607552000000000000) * (67108864000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (1246653496340880693019) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1093327781238337837) (67108864000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (417265846466384830367) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2781772272388803782147) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (417265846466384830367) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((2781772272388803782147 : Int) * (20615843020800000000000) + (444403318026509697941) * (68719476736000000000000)) * (206158430208000000000000) = (12789349997431508325851) * (68719476736000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (2781772272388803782147) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (444403318026509697941) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12789349997431508325851) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((417265846466384830367 : Int) * (103079215104000000000000) + (2222016647132548489097) * (10307921510400000000000)) * (103079215104000000000000) = (6394675111796396792767) * (10307921510400000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (417265846466384830367) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2222016647132548489097) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6394675111796396792767) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P07.g q11EdgeS005G015082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12789349997431508325851) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (6394675111796396792767) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (12789349997431508325851)) * (103079215104000000000000) = (12789349997431508325851) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (12789349997431508325851) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12789349997431508325851) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (6394675111796396792767)) * (51539607552000000000000) = (6394675111796396792767) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (6394675111796396792767) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6394675111796396792767) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P07.g q11EdgeS005G015082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12789349997431508325851) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (6394675111796396792767) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (99983602139802880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (4914394012375591157760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-209717501315100119050749763567338730886107 : Int) * (51539607552000000000000) - (6394675111796396792767) * (99983602139802880000000000000000000000000)) * (4914394012375591157760000000000000000000000000) = (-10917778364903883425445243871310248836402603139) * (99983602139802880000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-209717501315100119050749763567338730886107) (99983602139802880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (6394675111796396792767) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-10917778364903883425445243871310248836402603139) (4914394012375591157760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (204766417182316298240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (9828788024751182315520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-429501442492708707230620804660702485041357159 : Int) * (103079215104000000000000) - (12789349997431508325851) * (204766417182316298240000000000000000000000000)) * (9828788024751182315520000000000000000000000000) = (-21835556698613298542544509242686448250491003007) * (204766417182316298240000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-429501442492708707230620804660702485041357159) (204766417182316298240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (12789349997431508325851) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-21835556698613298542544509242686448250491003007) (9828788024751182315520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082E0.g q11EdgeS005G015082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G015082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F00.g q11EdgeS005G015082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P07.g q11EdgeS005G015082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-10917778364903883425445243871310248836402603139) (4914394012375591157760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-21835556698613298542544509242686448250491003007) (9828788024751182315520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (25769803776000000000000) + (13620403239837693538547) * (1)) * (25769803776000000000000) = (13620403239837693538547) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (13620403239837693538547) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (13620403239837693538547) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (13743895347200000000000) + (7264215062890679540137) * (1)) * (13743895347200000000000) = (7264215062890679540137) * (1) * (13743895347200000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (7264215062890679540137) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7264215062890679540137) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13620403239837693538547) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7264215062890679540137) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((13620403239837693538547 : Int) * (109951162777600000000000) + (25142659365902487624749) * (25769803776000000000000)) * (1649267441664000000000000) = (1248845697838149700838243) * (25769803776000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (13620403239837693538547) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (25142659365902487624749) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1248845697838149700838243) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((7264215062890679540137 : Int) * (549755813888000000000) + (125713296983076966277) * (13743895347200000000000)) * (6871947673600000000000) = (5203523743733801848531) * (13743895347200000000000) * (549755813888000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (7264215062890679540137) (13743895347200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (125713296983076966277) (549755813888000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5203523743733801848531) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F02.g q11EdgeS005G015082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1248845697838149700838243) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5203523743733801848531) (6871947673600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((1248845697838149700838243 : Int) * (549755813888000000000000) + (3279329924293644822183) * (1649267441664000000000000)) * (206158430208000000000000) = (157335460951378829413099) * (1649267441664000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (1248845697838149700838243) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3279329924293644822183) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (157335460951378829413099) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((5203523743733801848531 : Int) * (549755813888000000000000) + (3279329927093493129967) * (6871947673600000000000)) * (549755813888000000000000) = (419561229425797641012447) * (6871947673600000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (5203523743733801848531) (6871947673600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3279329927093493129967) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (419561229425797641012447) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F02.g q11EdgeS005G015082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F03.g q11EdgeS005G015082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (157335460951378829413099) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (419561229425797641012447) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((157335460951378829413099 : Int) * (1) + (0) * (206158430208000000000000)) * (206158430208000000000000) = (157335460951378829413099) * (206158430208000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (157335460951378829413099) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (157335460951378829413099) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((419561229425797641012447 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (419561229425797641012447) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (419561229425797641012447) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (419561229425797641012447) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F02.g q11EdgeS005G015082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F03.g q11EdgeS005G015082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F04.g q11EdgeS005G015082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (157335460951378829413099) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (419561229425797641012447) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (4914394012375591157760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (157260608396018917048320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-10917778364903883425445243871310248836402603139 : Int) * (549755813888000000000000) - (419561229425797641012447) * (4914394012375591157760000000000000000000000000)) * (157260608396018917048320000000000000000000000000) = (-469386654705834452800572784822289576364736816073) * (4914394012375591157760000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-10917778364903883425445243871310248836402603139) (4914394012375591157760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (419561229425797641012447) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-469386654705834452800572784822289576364736816073) (157260608396018917048320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (9828788024751182315520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (19657576049502364631040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-21835556698613298542544509242686448250491003007 : Int) * (206158430208000000000000) - (157335460951378829413099) * (9828788024751182315520000000000000000000000000)) * (19657576049502364631040000000000000000000000000) = (-58673331767898015082826411221405334707769115389) * (9828788024751182315520000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-21835556698613298542544509242686448250491003007) (9828788024751182315520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (157335460951378829413099) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-58673331767898015082826411221405334707769115389) (19657576049502364631040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082E0.g q11EdgeS005G015082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G015082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F00.g q11EdgeS005G015082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P07.g q11EdgeS005G015082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F02.g q11EdgeS005G015082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F03.g q11EdgeS005G015082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F04.g q11EdgeS005G015082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-469386654705834452800572784822289576364736816073) (157260608396018917048320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-58673331767898015082826411221405334707769115389) (19657576049502364631040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (549755813888) - (-118213957663) * (51539607552000000000000)) * (51539607552000000000000) = (15544572101331708314171) * (51539607552000000000000) * (549755813888) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-118213957663) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (15544572101331708314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (274877906944) - (-59106978851) * (103079215104000000000000)) * (103079215104000000000000) = (31089144210060469454039) * (103079215104000000000000) * (274877906944) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-59106978851) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (31089144210060469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G015082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15544572101331708314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (31089144210060469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (15544572101331708314171)) * (25769803776000000000000) = (15544572101331708314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (15544572101331708314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15544572101331708314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (31089144210060469454039)) * (51539607552000000000000) = (31089144210060469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (31089144210060469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (31089144210060469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G015082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15544572101331708314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (31089144210060469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (157260608396018917048320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (52420202798672972349440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-469386654705834452800572784822289576364736816073 : Int) * (51539607552000000000000) - (31089144210060469454039) * (157260608396018917048320000000000000000000000000)) * (52420202798672972349440000000000000000000000000) = (-188082545236881771041836957655451097316891438691) * (157260608396018917048320000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-469386654705834452800572784822289576364736816073) (157260608396018917048320000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (31089144210060469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-188082545236881771041836957655451097316891438691) (52420202798672972349440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (19657576049502364631040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (6552525349834121543680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-58673331767898015082826411221405334707769115389 : Int) * (25769803776000000000000) - (15544572101331708314171) * (19657576049502364631040000000000000000000000000)) * (6552525349834121543680000000000000000000000000) = (-23510318130226027870519542066434454964438663463) * (19657576049502364631040000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-58673331767898015082826411221405334707769115389) (19657576049502364631040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (15544572101331708314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-23510318130226027870519542066434454964438663463) (6552525349834121543680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082E0.g q11EdgeS005G015082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G015082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F00.g q11EdgeS005G015082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P07.g q11EdgeS005G015082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F02.g q11EdgeS005G015082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F03.g q11EdgeS005G015082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F04.g q11EdgeS005G015082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G015082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-188082545236881771041836957655451097316891438691) (52420202798672972349440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-23510318130226027870519542066434454964438663463) (6552525349834121543680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G015082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-188082545236881771041836957655451097316891438691) (52420202798672972349440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-23510318130226027870519542066434454964438663463) (6552525349834121543680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G015082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082E0.g q11EdgeS005G015082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G015082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F00.g q11EdgeS005G015082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P07.g q11EdgeS005G015082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F02.g q11EdgeS005G015082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F03.g q11EdgeS005G015082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F04.g q11EdgeS005G015082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G015082FS48.v))) q11EdgeS005G015082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082E0.g q11EdgeS005G015082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G015082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F00.g q11EdgeS005G015082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P00.g q11EdgeS005G015082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P01.g q11EdgeS005G015082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P02.g q11EdgeS005G015082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P03.g q11EdgeS005G015082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P04.g q11EdgeS005G015082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P05.g q11EdgeS005G015082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P06.g q11EdgeS005G015082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082P07.g q11EdgeS005G015082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F01.g q11EdgeS005G015082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F02.g q11EdgeS005G015082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F03.g q11EdgeS005G015082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G015082F04.g q11EdgeS005G015082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G015082FS48.v))) = q11EdgeS005G015082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G015082DCore_exact : q11DIcore q11EdgeS005G015082Xp q11EdgeS005G015082Yp q11EdgeS005G015082PE q11EdgeS005G015082FE q11EdgeS005G015082E0 q11EdgeS005G015082E2 q11LiteralS005G015082FS48 = q11EdgeS005G015082D := by
  refine q11DICore082_exact q11EdgeS005G015082Xp q11EdgeS005G015082Yp q11EdgeS005G015082PE q11EdgeS005G015082FE q11EdgeS005G015082E0 q11EdgeS005G015082E2 q11LiteralS005G015082FS48 q11EdgeGlobals082L11 q11EdgeS005G015082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G015082Xp = N3.frac (-93160088013000) (78112189171721) := by simp only [q11EdgeS005G015082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G015082Yp = N3.frac (-6437691320324109) (15622437834344200) := by simp only [q11EdgeS005G015082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G015082FS48.c0 = N3.frac (2712329917186792415378622569519263987516278443746455737477546702681945117706726228185272595680896578688561703185011452981505192038914231595236534911128515778183989122469785095687974402025327273197972294833158672095694205640487384219493823609532874572220039306455529460730006479453159843302696645236333422044599092849747907902130800485318527621234039137706775594831306007218618891120336037671173716333792621418476145083183045532922806885673606590153956550119291658830339124778178695384158858448406470094461908025937914759644063754766884396395392636491695578859979119532703579007046517421365343790228597202436527811199756965149851503897155883443334131846261833797925761) (7087659682439726091118116197653392494322298372053321454320603044921497926799559127262780420007309286039144379981670360406804365806285094033911299510571922623482459591907470690316132713551526061693939394123359859941770733461135832501075884214697459154468653823944840084984226176091897968178672310314158035041492674645336836968558437220635422657412189935637937462572700627672009108484540939529188040459909666148886175976344291409756117012099813621739573275166207191994347871579473525802824601974006667403931573675905174172919785215956673931995564817439225128198730938922817698331543089882995124851169297075985067628148236853728213111405818648598928258809461833797925761) := by simp only [q11LiteralS005G015082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G015082FS48.c1 = N3.frac (400966806686491912235324070153336976319739184921345420006657600305853072091821721807715333543336317250324945305610360637355408997122571570637528308569616210121007978765659227050811527799599212997794677277909270684443452053918662840686673856524910053135832559186865617676603577516196858334735135822901303140214830109840206847583790676478188854703357416575300980183742176678979644174719055716534545329400494105901097954639626075657514392765566996601773370690890093425684772256703614417561372113502031971036009962983433731266656818509123224547789926676905678988224908803872354168692045809547371882512397574495623237962800270001931962827123323040570416929270990160057847637185561395319) (553632613899511873865881717847957182584923009869740762265014225096271811698239873153372449725802240836619865115343963802626835467302531153680734469202683781313758846654970664655877002681796290673244260948454341393042603035845678423676088464037816420525698065536063777594695821319213918643765248265935949608487230579372222560722110686800732232675398645309927074584341476679581329976131041564815361909835810260964846898104347844503764321129986097920888151387873044979038053093024975423505385367630225367094441359310263474273141358776171967056706710457773635242889678900700868027383656473775414016250938838764135826932928595308426917949471845682802653505622157280929760412814438604681) := by simp only [q11LiteralS005G015082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G015082FS48.s0 = N3.frac (-6548143721270562239188798869078254237631958022907763420557227707515418792551930252629130728003806094351107697945073065195700714214993732495902816929006148217080522748133928947249165979100334083567506532864967974367494903202533859958372079294104351894910161750538944433596913698280953597109570892758242887807844876934671734216689287569402639812319392197380548384863060886057164786881174865170528234331818993502684827855876485862543935679796884669355233465761655534534055117683032968665184886082954466557559991961925338093670993552824267831214781484269854706201786830718356763752379982545617910279335707982235476585419231465076748936534057426833858648291740856480000000) (7087659682439726091118116197653392494322298372053321454320603044921497926799559127262780420007309286039144379981670360406804365806285094033911299510571922623482459591907470690316132713551526061693939394123359859941770733461135832501075884214697459154468653823944840084984226176091897968178672310314158035041492674645336836968558437220635422657412189935637937462572700627672009108484540939529188040459909666148886175976344291409756117012099813621739573275166207191994347871579473525802824601974006667403931573675905174172919785215956673931995564817439225128198730938922817698331543089882995124851169297075985067628148236853728213111405818648598928258809461833797925761) := by simp only [q11LiteralS005G015082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G015082FS48.s1 = N3.frac (381752133077005101959769886036161437516597379534429851843755084099409963974820627850109281451095453147580413838557985648062715644900928438216324120341612243725673821205781324589854720995398696619601883754733849856915270546756989463652140012686593836345570985677779329889394557294758882712474432703535561773740875394924304061717458790007595819226570633051285168190731606582155461302716575710109577903403598567755597805139578997945986111159079207480482626029780985948094560523332976333858081193139095517567235148527071493095923296524968010340053160978959978246259056397550007498091423969212734673205878020388081012534513473985217356408521186611302464940845360052020617717593790000000) (553632613899511873865881717847957182584923009869740762265014225096271811698239873153372449725802240836619865115343963802626835467302531153680734469202683781313758846654970664655877002681796290673244260948454341393042603035845678423676088464037816420525698065536063777594695821319213918643765248265935949608487230579372222560722110686800732232675398645309927074584341476679581329976131041564815361909835810260964846898104347844503764321129986097920888151387873044979038053093024975423505385367630225367094441359310263474273141358776171967056706710457773635242889678900700868027383656473775414016250938838764135826932928595308426917949471845682802653505622157280929760412814438604681) := by simp only [q11LiteralS005G015082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G015082FS48.v.lo = N3.frac (-59106978851) (274877906944) := by simp only [q11LiteralS005G015082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G015082FS48.v.hi = N3.frac (-118213957663) (549755813888) := by simp only [q11LiteralS005G015082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G015082FS48.d.lo = N3.frac (50908839157) (274877906944) := by simp only [q11LiteralS005G015082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G015082FS48.d.hi = N3.frac (203635357503) (1099511627776) := by simp only [q11LiteralS005G015082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G015082P00.g.lo = N3.frac (41586863941) (1099511627776) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G015082P00.g.hi = N3.frac (41586863949) (1099511627776) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G015082P00.l.lo = N3.frac (301903886733) (2199023255552) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G015082P00.l.hi = N3.frac (37737985845) (274877906944) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G015082P00.a.lo = N3.frac (205063252437) (549755813888) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G015082P00.a.hi = N3.frac (102531626219) (274877906944) := by simp only [q11EdgeS005G015082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G015082PE.getD 0 dflt).g.lo = q11EdgeS005G015082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G015082PE.getD 0 dflt).g.lo = N3.frac (41586863941) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G015082PE.getD 0 dflt).g.hi = q11EdgeS005G015082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G015082PE.getD 0 dflt).g.hi = N3.frac (41586863949) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G015082PE.getD 0 dflt).l.lo = q11EdgeS005G015082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G015082PE.getD 0 dflt).l.lo = N3.frac (301903886733) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G015082PE.getD 0 dflt).l.hi = q11EdgeS005G015082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G015082PE.getD 0 dflt).l.hi = N3.frac (37737985845) (274877906944) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G015082PE.getD 0 dflt).a.lo = q11EdgeS005G015082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G015082PE.getD 0 dflt).a.lo = N3.frac (205063252437) (549755813888) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G015082PE.getD 0 dflt).a.hi = q11EdgeS005G015082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G015082PE.getD 0 dflt).a.hi = N3.frac (102531626219) (274877906944) := hBridge33.trans hBridge22
  have hInt35 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-93160088013000 : Int) * 1 < (0 : Int) * 78112189171721 := by decide +kernel
  have hBridge38 : q11EdgeS005G015082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-93160088013000 : Int) * (37737985845 : Int) * (2683914383292056184291328 : Int) = (-439459260344193521998125 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) = N3.frac (-439459260344193521998125) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-93160088013000 : Int) * (301903886733 : Int) * (21471315066336449474330624 : Int) = (-3515674082439132878941125 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) = N3.frac (-3515674082439132878941125) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (15622437834344200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-6437691320324109 : Int) * 1 < (0 : Int) * 15622437834344200 := by decide +kernel
  have hBridge52 : q11EdgeS005G015082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-6437691320324109 : Int) * (102531626219 : Int) * (4294263013267289894866124800 : Int) = (-660066960168772141922213871 : Int) * 15622437834344200 * 274877906944 := by decide +kernel
  have hBridge57 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi) = N3.frac (-660066960168772141922213871) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-6437691320324109 : Int) * (205063252437 : Int) * (8588526026534579789732249600 : Int) = (-1320133920331106592524103633 : Int) * 15622437834344200 * 549755813888 := by decide +kernel
  have hBridge62 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo) = N3.frac (-1320133920331106592524103633) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-439459260344193521998125 : Int) * 4294263013267289894866124800 + (-660066960168772141922213871 : Int) * 2683914383292056184291328) * (4294263013267289894866124800 : Int) = (-1363201776719481777119213871 : Int) * 2683914383292056184291328 * 4294263013267289894866124800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) = N3.frac (-1363201776719481777119213871) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-3515674082439132878941125 : Int) * 8588526026534579789732249600 + (-1320133920331106592524103633 : Int) * 21471315066336449474330624) * (8588526026534579789732249600 : Int) = (-2726403553306759744100553633 : Int) * 21471315066336449474330624 * 8588526026534579789732249600 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) = N3.frac (-2726403553306759744100553633) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G015082P01.g.lo = N3.frac (25233709089) (1099511627776) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G015082P01.g.hi = N3.frac (6308427273) (274877906944) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G015082P01.l.lo = N3.frac (225011272343) (2199023255552) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G015082P01.l.hi = N3.frac (225011272345) (2199023255552) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G015082P01.a.lo = N3.frac (147186596599) (549755813888) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G015082P01.a.hi = N3.frac (18398324575) (68719476736) := by simp only [q11EdgeS005G015082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G015082PE.getD 1 dflt).g.lo = q11EdgeS005G015082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G015082PE.getD 1 dflt).g.lo = N3.frac (25233709089) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G015082PE.getD 1 dflt).g.hi = q11EdgeS005G015082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G015082PE.getD 1 dflt).g.hi = N3.frac (6308427273) (274877906944) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G015082PE.getD 1 dflt).l.lo = q11EdgeS005G015082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G015082PE.getD 1 dflt).l.lo = N3.frac (225011272343) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G015082PE.getD 1 dflt).l.hi = q11EdgeS005G015082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G015082PE.getD 1 dflt).l.hi = N3.frac (225011272345) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G015082PE.getD 1 dflt).a.lo = q11EdgeS005G015082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G015082PE.getD 1 dflt).a.lo = N3.frac (147186596599) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G015082PE.getD 1 dflt).a.hi = q11EdgeS005G015082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G015082PE.getD 1 dflt).a.hi = N3.frac (18398324575) (68719476736) := hBridge89.trans hBridge78
  have hInt91 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-93160088013000 : Int) * (225011272345 : Int) * (21471315066336449474330624 : Int) = (-2620258741947164112560625 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) = N3.frac (-2620258741947164112560625) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-93160088013000 : Int) * (225011272343 : Int) * (21471315066336449474330624 : Int) = (-2620258741923874090557375 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) = N3.frac (-2620258741923874090557375) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (42942630132672898948661248 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-6437691320324109 : Int) * (18398324575 : Int) * (42942630132672898948661248 : Int) = (-4737709376999330063187147 : Int) * 15622437834344200 * 68719476736 := by decide +kernel
  have hBridge105 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi) = N3.frac (-4737709376999330063187147) (42942630132672898948661248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-6437691320324109 : Int) * (147186596599 : Int) * (8588526026534579789732249600 : Int) = (-947541875393428321317105291 : Int) * 15622437834344200 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo) = N3.frac (-947541875393428321317105291) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (42942630132672898948661248 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (42942630132672898948661248 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-2620258741947164112560625 : Int) * 42942630132672898948661248 + (-4737709376999330063187147 : Int) * 21471315066336449474330624) * (42942630132672898948661248 : Int) = (-9978226860893658288308397 : Int) * 21471315066336449474330624 * 42942630132672898948661248 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) = N3.frac (-9978226860893658288308397) (42942630132672898948661248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-2620258741923874090557375 : Int) * 8588526026534579789732249600 + (-947541875393428321317105291 : Int) * 21471315066336449474330624) * (8588526026534579789732249600 : Int) = (-1995645372162977957540055291 : Int) * 21471315066336449474330624 * 8588526026534579789732249600 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) = N3.frac (-1995645372162977957540055291) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G015082P02.g.lo = N3.frac (12959820179) (1099511627776) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G015082P02.g.hi = N3.frac (6479910091) (549755813888) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G015082P02.l.lo = N3.frac (172114919379) (2199023255552) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G015082P02.l.hi = N3.frac (172114919381) (2199023255552) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G015082P02.a.lo = N3.frac (85776890549) (549755813888) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G015082P02.a.hi = N3.frac (42888445275) (274877906944) := by simp only [q11EdgeS005G015082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G015082PE.getD 2 dflt).g.lo = q11EdgeS005G015082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G015082PE.getD 2 dflt).g.lo = N3.frac (12959820179) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G015082PE.getD 2 dflt).g.hi = q11EdgeS005G015082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G015082PE.getD 2 dflt).g.hi = N3.frac (6479910091) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G015082PE.getD 2 dflt).l.lo = q11EdgeS005G015082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G015082PE.getD 2 dflt).l.lo = N3.frac (172114919379) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G015082PE.getD 2 dflt).l.hi = q11EdgeS005G015082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G015082PE.getD 2 dflt).l.hi = N3.frac (172114919381) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G015082PE.getD 2 dflt).a.lo = q11EdgeS005G015082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G015082PE.getD 2 dflt).a.lo = N3.frac (85776890549) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G015082PE.getD 2 dflt).a.hi = q11EdgeS005G015082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G015082PE.getD 2 dflt).a.hi = N3.frac (42888445275) (274877906944) := hBridge137.trans hBridge126
  have hInt139 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-93160088013000 : Int) * (172114919381 : Int) * (21471315066336449474330624 : Int) = (-2004280129735544934994125 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) = N3.frac (-2004280129735544934994125) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-93160088013000 : Int) * (172114919379 : Int) * (21471315066336449474330624 : Int) = (-2004280129712254912990875 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) = N3.frac (-2004280129712254912990875) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (171770520530691595794644992 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-6437691320324109 : Int) * (42888445275 : Int) * (171770520530691595794644992 : Int) = (-11044102875562521764385399 : Int) * 15622437834344200 * 274877906944 := by decide +kernel
  have hBridge153 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi) = N3.frac (-11044102875562521764385399) (171770520530691595794644992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-6437691320324109 : Int) * (85776890549 : Int) * (8588526026534579789732249600 : Int) = (-552205143771688396898945841 : Int) * 15622437834344200 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo) = N3.frac (-552205143771688396898945841) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (171770520530691595794644992 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (171770520530691595794644992 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-2004280129735544934994125 : Int) * 171770520530691595794644992 + (-11044102875562521764385399 : Int) * 21471315066336449474330624) * (171770520530691595794644992 : Int) = (-27078343913446881244338399 : Int) * 21471315066336449474330624 * 171770520530691595794644992 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) = N3.frac (-27078343913446881244338399) (171770520530691595794644992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-2004280129712254912990875 : Int) * 8588526026534579789732249600 + (-552205143771688396898945841 : Int) * 21471315066336449474330624) * (8588526026534579789732249600 : Int) = (-1353917195656590362095295841 : Int) * 21471315066336449474330624 * 8588526026534579789732249600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) = N3.frac (-1353917195656590362095295841) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G015082P03.g.lo = N3.frac (392347953) (137438953472) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G015082P03.g.hi = N3.frac (784695907) (274877906944) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G015082P03.l.lo = N3.frac (147022350289) (2199023255552) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G015082P03.l.hi = N3.frac (147022350291) (2199023255552) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G015082P03.a.lo = N3.frac (22140413667) (549755813888) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G015082P03.a.hi = N3.frac (5535103417) (137438953472) := by simp only [q11EdgeS005G015082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G015082PE.getD 3 dflt).g.lo = q11EdgeS005G015082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G015082PE.getD 3 dflt).g.lo = N3.frac (392347953) (137438953472) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G015082PE.getD 3 dflt).g.hi = q11EdgeS005G015082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G015082PE.getD 3 dflt).g.hi = N3.frac (784695907) (274877906944) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G015082PE.getD 3 dflt).l.lo = q11EdgeS005G015082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G015082PE.getD 3 dflt).l.lo = N3.frac (147022350289) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G015082PE.getD 3 dflt).l.hi = q11EdgeS005G015082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G015082PE.getD 3 dflt).l.hi = N3.frac (147022350291) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G015082PE.getD 3 dflt).a.lo = q11EdgeS005G015082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G015082PE.getD 3 dflt).a.lo = N3.frac (22140413667) (549755813888) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G015082PE.getD 3 dflt).a.hi = q11EdgeS005G015082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G015082PE.getD 3 dflt).a.hi = N3.frac (5535103417) (137438953472) := hBridge185.trans hBridge174
  have hInt187 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-93160088013000 : Int) * (147022350291 : Int) * (21471315066336449474330624 : Int) = (-1712076886623459520222875 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) = N3.frac (-1712076886623459520222875) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-93160088013000 : Int) * (147022350289 : Int) * (21471315066336449474330624 : Int) = (-1712076886600169498219625 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) = N3.frac (-1712076886600169498219625) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (2147131506633644947433062400 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-6437691320324109 : Int) * (5535103417 : Int) * (2147131506633644947433062400 : Int) = (-35633287224717217273380453 : Int) * 15622437834344200 * 137438953472 := by decide +kernel
  have hBridge201 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi) = N3.frac (-35633287224717217273380453) (2147131506633644947433062400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-6437691320324109 : Int) * (22140413667 : Int) * (8588526026534579789732249600 : Int) = (-142533148892431177773197703 : Int) * 15622437834344200 * 549755813888 := by decide +kernel
  have hBridge206 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo) = N3.frac (-142533148892431177773197703) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (2147131506633644947433062400 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (2147131506633644947433062400 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-1712076886623459520222875 : Int) * 2147131506633644947433062400 + (-35633287224717217273380453 : Int) * 21471315066336449474330624) * (2147131506633644947433062400 : Int) = (-206840975887063169295667953 : Int) * 21471315066336449474330624 * 2147131506633644947433062400 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) = N3.frac (-206840975887063169295667953) (2147131506633644947433062400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-1712076886600169498219625 : Int) * 8588526026534579789732249600 + (-142533148892431177773197703 : Int) * 21471315066336449474330624) * (8588526026534579789732249600 : Int) = (-827363903532498977061047703 : Int) * 21471315066336449474330624 * 8588526026534579789732249600 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) = N3.frac (-827363903532498977061047703) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G015082P04.g.lo = N3.frac (-3019829167) (549755813888) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G015082P04.g.hi = N3.frac (-6039658331) (1099511627776) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G015082P04.l.lo = N3.frac (151690560777) (2199023255552) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G015082P04.l.hi = N3.frac (151690560779) (2199023255552) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G015082P04.a.lo = N3.frac (-21046285705) (274877906944) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G015082P04.a.hi = N3.frac (-42092571409) (549755813888) := by simp only [q11EdgeS005G015082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G015082PE.getD 4 dflt).g.lo = q11EdgeS005G015082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G015082PE.getD 4 dflt).g.lo = N3.frac (-3019829167) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G015082PE.getD 4 dflt).g.hi = q11EdgeS005G015082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G015082PE.getD 4 dflt).g.hi = N3.frac (-6039658331) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G015082PE.getD 4 dflt).l.lo = q11EdgeS005G015082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G015082PE.getD 4 dflt).l.lo = N3.frac (151690560777) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G015082PE.getD 4 dflt).l.hi = q11EdgeS005G015082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G015082PE.getD 4 dflt).l.hi = N3.frac (151690560779) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G015082PE.getD 4 dflt).a.lo = q11EdgeS005G015082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G015082PE.getD 4 dflt).a.lo = N3.frac (-21046285705) (274877906944) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G015082PE.getD 4 dflt).a.hi = q11EdgeS005G015082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G015082PE.getD 4 dflt).a.hi = N3.frac (-42092571409) (549755813888) := hBridge233.trans hBridge222
  have hInt235 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-93160088013000 : Int) * (151690560779 : Int) * (21471315066336449474330624 : Int) = (-1766438249114120730265875 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) = N3.frac (-1766438249114120730265875) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-93160088013000 : Int) * (151690560777 : Int) * (21471315066336449474330624 : Int) = (-1766438249090830708262625 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) = N3.frac (-1766438249090830708262625) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-6437691320324109 : Int) * (-42092571409 : Int) * (8588526026534579789732249600 : Int) = (270978981609842051106799581 : Int) * 15622437834344200 * 549755813888 := by decide +kernel
  have hBridge249 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi) = N3.frac (270978981609842051106799581) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-6437691320324109 : Int) * (-21046285705 : Int) * (858852602653457978973224960 : Int) = (27097898161627974242712369 : Int) * 15622437834344200 * 274877906944 := by decide +kernel
  have hBridge254 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo) = N3.frac (27097898161627974242712369) (858852602653457978973224960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-1766438249114120730265875 : Int) * 8588526026534579789732249600 + (270978981609842051106799581 : Int) * 21471315066336449474330624) * (8588526026534579789732249600 : Int) = (-435596318035806240999550419 : Int) * 21471315066336449474330624 * 8588526026534579789732249600 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) = N3.frac (-435596318035806240999550419) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-1766438249090830708262625 : Int) * 858852602653457978973224960 + (27097898161627974242712369 : Int) * 21471315066336449474330624) * (858852602653457978973224960 : Int) = (-43559631802005254087792631 : Int) * 21471315066336449474330624 * 858852602653457978973224960 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) = N3.frac (-43559631802005254087792631) (858852602653457978973224960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G015082P05.g.lo = N3.frac (-16436406867) (1099511627776) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G015082P05.g.hi = N3.frac (-1027275429) (68719476736) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G015082P05.l.lo = N3.frac (185747795299) (2199023255552) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G015082P05.l.hi = N3.frac (185747795301) (2199023255552) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G015082P05.a.lo = N3.frac (-210398601913) (1099511627776) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G015082P05.a.hi = N3.frac (-210398601911) (1099511627776) := by simp only [q11EdgeS005G015082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G015082PE.getD 5 dflt).g.lo = q11EdgeS005G015082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G015082PE.getD 5 dflt).g.lo = N3.frac (-16436406867) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G015082PE.getD 5 dflt).g.hi = q11EdgeS005G015082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G015082PE.getD 5 dflt).g.hi = N3.frac (-1027275429) (68719476736) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G015082PE.getD 5 dflt).l.lo = q11EdgeS005G015082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G015082PE.getD 5 dflt).l.lo = N3.frac (185747795299) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G015082PE.getD 5 dflt).l.hi = q11EdgeS005G015082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G015082PE.getD 5 dflt).l.hi = N3.frac (185747795301) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G015082PE.getD 5 dflt).a.lo = q11EdgeS005G015082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G015082PE.getD 5 dflt).a.lo = N3.frac (-210398601913) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G015082PE.getD 5 dflt).a.hi = q11EdgeS005G015082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G015082PE.getD 5 dflt).a.hi = N3.frac (-210398601911) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-93160088013000 : Int) * (185747795301 : Int) * (21471315066336449474330624 : Int) = (-2163035119807733478364125 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) = N3.frac (-2163035119807733478364125) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-93160088013000 : Int) * (185747795299 : Int) * (21471315066336449474330624 : Int) = (-2163035119784443456360875 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) = N3.frac (-2163035119784443456360875) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-6437691320324109 : Int) * (-210398601911 : Int) * (17177052053069159579464499200 : Int) = (1354481253330772192986772299 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi) = N3.frac (1354481253330772192986772299) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-6437691320324109 : Int) * (-210398601913 : Int) * (17177052053069159579464499200 : Int) = (1354481253343647575627420517 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo) = N3.frac (1354481253343647575627420517) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-2163035119807733478364125 : Int) * 17177052053069159579464499200 + (1354481253330772192986772299 : Int) * 21471315066336449474330624) * (17177052053069159579464499200 : Int) = (-375946842515414589704527701 : Int) * 21471315066336449474330624 * 17177052053069159579464499200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) = N3.frac (-375946842515414589704527701) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-2163035119784443456360875 : Int) * 17177052053069159579464499200 + (1354481253343647575627420517 : Int) * 21471315066336449474330624) * (17177052053069159579464499200 : Int) = (-375946842483907189461279483 : Int) * 21471315066336449474330624 * 17177052053069159579464499200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) = N3.frac (-375946842483907189461279483) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G015082P06.g.lo = N3.frac (-14908618695) (549755813888) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G015082P06.g.hi = N3.frac (-29817237387) (1099511627776) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G015082P06.l.lo = N3.frac (30823402511) (274877906944) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G015082P06.l.hi = N3.frac (61646805023) (549755813888) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G015082P06.a.lo = N3.frac (-331259236887) (1099511627776) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G015082P06.a.hi = N3.frac (-331259236885) (1099511627776) := by simp only [q11EdgeS005G015082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G015082PE.getD 6 dflt).g.lo = q11EdgeS005G015082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G015082PE.getD 6 dflt).g.lo = N3.frac (-14908618695) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G015082PE.getD 6 dflt).g.hi = q11EdgeS005G015082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G015082PE.getD 6 dflt).g.hi = N3.frac (-29817237387) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G015082PE.getD 6 dflt).l.lo = q11EdgeS005G015082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G015082PE.getD 6 dflt).l.lo = N3.frac (30823402511) (274877906944) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G015082PE.getD 6 dflt).l.hi = q11EdgeS005G015082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G015082PE.getD 6 dflt).l.hi = N3.frac (61646805023) (549755813888) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G015082PE.getD 6 dflt).a.lo = q11EdgeS005G015082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G015082PE.getD 6 dflt).a.lo = N3.frac (-331259236887) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G015082PE.getD 6 dflt).a.hi = q11EdgeS005G015082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G015082PE.getD 6 dflt).a.hi = N3.frac (-331259236885) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-93160088013000 : Int) * (61646805023 : Int) * (5367828766584112368582656 : Int) = (-717877722707866311162375 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge335 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) = N3.frac (-717877722707866311162375) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-93160088013000 : Int) * (30823402511 : Int) * (2683914383292056184291328 : Int) = (-358938861348110650080375 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge340 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) = N3.frac (-358938861348110650080375) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-6437691320324109 : Int) * (-331259236885 : Int) * (3435410410613831915892899840 : Int) = (426508942814350487641512093 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi) = N3.frac (426508942814350487641512093) (3435410410613831915892899840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-6437691320324109 : Int) * (-331259236887 : Int) * (17177052053069159579464499200 : Int) = (2132544714084627820848208683 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo) = N3.frac (2132544714084627820848208683) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-717877722707866311162375 : Int) * 3435410410613831915892899840 + (426508942814350487641512093 : Int) * 5367828766584112368582656) * (3435410410613831915892899840 : Int) = (-32932799718683951502407907 : Int) * 5367828766584112368582656 * 3435410410613831915892899840 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) = N3.frac (-32932799718683951502407907) (3435410410613831915892899840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-358938861348110650080375 : Int) * 17177052053069159579464499200 + (2132544714084627820848208683 : Int) * 2683914383292056184291328) * (17177052053069159579464499200 : Int) = (-164663998543280339666191317 : Int) * 2683914383292056184291328 * 17177052053069159579464499200 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) = N3.frac (-164663998543280339666191317) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G015082P07.g.lo = N3.frac (-47730319755) (1099511627776) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G015082P07.g.hi = N3.frac (-47730319175) (1099511627776) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G015082P07.l.lo = N3.frac (164993212133) (1099511627776) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G015082P07.l.hi = N3.frac (41248303349) (274877906944) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G015082P07.a.lo = N3.frac (-3472020489) (8589934592) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G015082P07.a.hi = N3.frac (-222209311295) (549755813888) := by simp only [q11EdgeS005G015082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G015082PE.getD 7 dflt).g.lo = q11EdgeS005G015082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G015082PE.getD 7 dflt).g.lo = N3.frac (-47730319755) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G015082PE.getD 7 dflt).g.hi = q11EdgeS005G015082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G015082PE.getD 7 dflt).g.hi = N3.frac (-47730319175) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G015082PE.getD 7 dflt).l.lo = q11EdgeS005G015082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G015082PE.getD 7 dflt).l.lo = N3.frac (164993212133) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G015082PE.getD 7 dflt).l.hi = q11EdgeS005G015082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G015082PE.getD 7 dflt).l.hi = N3.frac (41248303349) (274877906944) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G015082PE.getD 7 dflt).a.lo = q11EdgeS005G015082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G015082PE.getD 7 dflt).a.lo = N3.frac (-3472020489) (8589934592) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G015082PE.getD 7 dflt).a.hi = q11EdgeS005G015082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G015082PE.getD 7 dflt).a.hi = N3.frac (-222209311295) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-93160088013000 : Int) * (41248303349 : Int) * (2683914383292056184291328 : Int) = (-480336946297470331942125 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge383 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) = N3.frac (-480336946297470331942125) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (10735657533168224737165312 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-93160088013000 : Int) * (164993212133 : Int) * (10735657533168224737165312 : Int) = (-1921347770482232432716125 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) = N3.frac (-1921347770482232432716125) (10735657533168224737165312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (1717705205306915957946449920 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-6437691320324109 : Int) * (-222209311295 : Int) * (1717705205306915957946449920 : Int) = (286102990923803899414902231 : Int) * 15622437834344200 * 549755813888 := by decide +kernel
  have hBridge393 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi) = N3.frac (286102990923803899414902231) (1717705205306915957946449920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (134195719164602809214566400 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-6437691320324109 : Int) * (-3472020489 : Int) * (134195719164602809214566400 : Int) = (22351796166022768568669301 : Int) * 15622437834344200 * 8589934592 := by decide +kernel
  have hBridge398 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo) = N3.frac (22351796166022768568669301) (134195719164602809214566400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (1717705205306915957946449920 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (1717705205306915957946449920 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-480336946297470331942125 : Int) * 1717705205306915957946449920 + (286102990923803899414902231 : Int) * 2683914383292056184291328) * (1717705205306915957946449920 : Int) = (-21312654706577113028057769 : Int) * 2683914383292056184291328 * 1717705205306915957946449920 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)) = N3.frac (-21312654706577113028057769) (1717705205306915957946449920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (10735657533168224737165312 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (134195719164602809214566400 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (268391438329205618429132800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-1921347770482232432716125 : Int) * 134195719164602809214566400 + (22351796166022768568669301 : Int) * 10735657533168224737165312) * (268391438329205618429132800 : Int) = (-3330101930010273680564523 : Int) * 10735657533168224737165312 * 134195719164602809214566400 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)) = N3.frac (-3330101930010273680564523) (268391438329205618429132800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G015082P08.g.lo = N3.frac (-35715915039) (549755813888) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G015082P08.g.hi = N3.frac (-35715915025) (549755813888) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G015082P08.l.lo = N3.frac (215484875867) (1099511627776) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G015082P08.l.hi = N3.frac (107742437955) (549755813888) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G015082P08.a.lo = N3.frac (-548448309183) (1099511627776) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G015082P08.a.hi = N3.frac (-548448309181) (1099511627776) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G015082PE.getD 8 dflt).g.lo = q11EdgeS005G015082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G015082PE.getD 8 dflt).g.lo = N3.frac (-35715915039) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G015082PE.getD 8 dflt).g.hi = q11EdgeS005G015082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G015082PE.getD 8 dflt).g.hi = N3.frac (-35715915025) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G015082PE.getD 8 dflt).l.lo = q11EdgeS005G015082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G015082PE.getD 8 dflt).l.lo = N3.frac (215484875867) (1099511627776) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G015082PE.getD 8 dflt).l.hi = q11EdgeS005G015082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G015082PE.getD 8 dflt).l.hi = N3.frac (107742437955) (549755813888) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G015082PE.getD 8 dflt).a.lo = q11EdgeS005G015082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G015082PE.getD 8 dflt).a.lo = N3.frac (-548448309183) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G015082PE.getD 8 dflt).a.hi = q11EdgeS005G015082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G015082PE.getD 8 dflt).a.hi = N3.frac (-548448309181) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-93160088013000 : Int) * (107742437955 : Int) * (5367828766584112368582656 : Int) = (-1254661875327873966676875 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge431 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) = N3.frac (-1254661875327873966676875) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (10735657533168224737165312 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-93160088013000 : Int) * (215484875867 : Int) * (10735657533168224737165312 : Int) = (-2509323750155012460283875 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge436 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) = N3.frac (-2509323750155012460283875) (10735657533168224737165312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-6437691320324109 : Int) * (-548448309181 : Int) * (17177052053069159579464499200 : Int) = (3530740919660957041960344729 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi) = N3.frac (3530740919660957041960344729) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-6437691320324109 : Int) * (-548448309183 : Int) * (17177052053069159579464499200 : Int) = (3530740919673832424600992947 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo) = N3.frac (3530740919673832424600992947) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-1254661875327873966676875 : Int) * 17177052053069159579464499200 + (3530740919660957041960344729 : Int) * 5367828766584112368582656) * (17177052053069159579464499200 : Int) = (-484177081388239651405655271 : Int) * 5367828766584112368582656 * 17177052053069159579464499200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi)) = N3.frac (-484177081388239651405655271) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (10735657533168224737165312 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-2509323750155012460283875 : Int) * 17177052053069159579464499200 + (3530740919673832424600992947 : Int) * 10735657533168224737165312) * (17177052053069159579464499200 : Int) = (-484177080574187511853207053 : Int) * 10735657533168224737165312 * 17177052053069159579464499200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo)) = N3.frac (-484177080574187511853207053) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G015082F00.g.lo = N3.frac (280412187657) (1099511627776) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G015082F00.g.hi = N3.frac (140206093831) (549755813888) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G015082F00.l.lo = N3.frac (126238656007) (274877906944) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G015082F00.l.hi = N3.frac (252477312015) (549755813888) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G015082F00.a.lo = N3.frac (456287295097) (549755813888) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G015082F00.a.hi = N3.frac (228143647549) (274877906944) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G015082FE.getD 0 dflt).g.lo = q11EdgeS005G015082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G015082FE.getD 0 dflt).g.lo = N3.frac (280412187657) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G015082FE.getD 0 dflt).g.hi = q11EdgeS005G015082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G015082FE.getD 0 dflt).g.hi = N3.frac (140206093831) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G015082FE.getD 0 dflt).l.lo = q11EdgeS005G015082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G015082FE.getD 0 dflt).l.lo = N3.frac (126238656007) (274877906944) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G015082FE.getD 0 dflt).l.hi = q11EdgeS005G015082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G015082FE.getD 0 dflt).l.hi = N3.frac (252477312015) (549755813888) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G015082FE.getD 0 dflt).a.lo = q11EdgeS005G015082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G015082FE.getD 0 dflt).a.lo = N3.frac (456287295097) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G015082FE.getD 0 dflt).a.hi = q11EdgeS005G015082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G015082FE.getD 0 dflt).a.hi = N3.frac (228143647549) (274877906944) := hBridge473.trans hBridge462
  have hInt475 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-93160088013000 : Int) * (252477312015 : Int) * (5367828766584112368582656 : Int) = (-2940101076075382797024375 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge479 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) = N3.frac (-2940101076075382797024375) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-93160088013000 : Int) * (126238656007 : Int) * (2683914383292056184291328 : Int) = (-1470050538031868893011375 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge484 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) = N3.frac (-1470050538031868893011375) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-6437691320324109 : Int) * (228143647549 : Int) * (4294263013267289894866124800 : Int) = (-1468718379613279984143458841 : Int) * 15622437834344200 * 274877906944 := by decide +kernel
  have hBridge489 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi) = N3.frac (-1468718379613279984143458841) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-6437691320324109 : Int) * (456287295097 : Int) * (8588526026534579789732249600 : Int) = (-2937436759220122276966593573 : Int) * 15622437834344200 * 549755813888 := by decide +kernel
  have hBridge494 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo) = N3.frac (-2937436759220122276966593573) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-2940101076075382797024375 : Int) * 4294263013267289894866124800 + (-1468718379613279984143458841 : Int) * 5367828766584112368582656) * (4294263013267289894866124800 : Int) = (-3820799240473586221762958841 : Int) * 5367828766584112368582656 * 4294263013267289894866124800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)) = N3.frac (-3820799240473586221762958841) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-1470050538031868893011375 : Int) * 8588526026534579789732249600 + (-2937436759220122276966593573 : Int) * 2683914383292056184291328) * (8588526026534579789732249600 : Int) = (-7641598480922102734602993573 : Int) * 2683914383292056184291328 * 8588526026534579789732249600 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)) = N3.frac (-7641598480922102734602993573) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G015082F01.g.lo = N3.frac (513600198299) (549755813888) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G015082F01.g.hi = N3.frac (513600198381) (549755813888) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G015082F01.l.lo = N3.frac (1940650649345) (2199023255552) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G015082F01.l.hi = N3.frac (1940650649493) (2199023255552) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G015082F01.a.lo = N3.frac (305932489205) (274877906944) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G015082F01.a.hi = N3.frac (611864978411) (549755813888) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G015082FE.getD 1 dflt).g.lo = q11EdgeS005G015082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G015082FE.getD 1 dflt).g.lo = N3.frac (513600198299) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G015082FE.getD 1 dflt).g.hi = q11EdgeS005G015082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G015082FE.getD 1 dflt).g.hi = N3.frac (513600198381) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G015082FE.getD 1 dflt).l.lo = q11EdgeS005G015082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G015082FE.getD 1 dflt).l.lo = N3.frac (1940650649345) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G015082FE.getD 1 dflt).l.hi = q11EdgeS005G015082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G015082FE.getD 1 dflt).l.hi = N3.frac (1940650649493) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G015082FE.getD 1 dflt).a.lo = q11EdgeS005G015082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G015082FE.getD 1 dflt).a.lo = N3.frac (305932489205) (274877906944) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G015082FE.getD 1 dflt).a.hi = q11EdgeS005G015082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G015082FE.getD 1 dflt).a.hi = N3.frac (611864978411) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-93160088013000 : Int) * (1940650649493 : Int) * (21471315066336449474330624 : Int) = (-22598898163656686728426125 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) = N3.frac (-22598898163656686728426125) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-93160088013000 : Int) * (1940650649345 : Int) * (21471315066336449474330624 : Int) = (-22598898161933225100185625 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) = N3.frac (-22598898161933225100185625) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-6437691320324109 : Int) * (611864978411 : Int) * (8588526026534579789732249600 : Int) = (-3938997860726793038807810799 : Int) * 15622437834344200 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi) = N3.frac (-3938997860726793038807810799) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-6437691320324109 : Int) * (305932489205 : Int) * (858852602653457978973224960 : Int) = (-393899786072035534748748669 : Int) * 15622437834344200 * 274877906944 := by decide +kernel
  have hBridge542 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo) = N3.frac (-393899786072035534748748669) (858852602653457978973224960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-22598898163656686728426125 : Int) * 8588526026534579789732249600 + (-3938997860726793038807810799 : Int) * 21471315066336449474330624) * (8588526026534579789732249600 : Int) = (-12978557126189467730178260799 : Int) * 21471315066336449474330624 * 8588526026534579789732249600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) = N3.frac (-12978557126189467730178260799) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-22598898161933225100185625 : Int) * 858852602653457978973224960 + (-393899786072035534748748669 : Int) * 21471315066336449474330624) * (858852602653457978973224960 : Int) = (-1297855712549364538756173669 : Int) * 21471315066336449474330624 * 858852602653457978973224960 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) = N3.frac (-1297855712549364538756173669) (858852602653457978973224960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G015082F02.g.lo = N3.frac (2183931645549) (1099511627776) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G015082F02.g.hi = N3.frac (1091965823399) (549755813888) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G015082F02.l.lo = N3.frac (2654137029199) (2199023255552) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G015082F02.l.hi = N3.frac (1327068514993) (1099511627776) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G015082F02.a.lo = N3.frac (1369514888593) (1099511627776) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G015082F02.a.hi = N3.frac (1369514888595) (1099511627776) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G015082FE.getD 2 dflt).g.lo = q11EdgeS005G015082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G015082FE.getD 2 dflt).g.lo = N3.frac (2183931645549) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G015082FE.getD 2 dflt).g.hi = q11EdgeS005G015082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G015082FE.getD 2 dflt).g.hi = N3.frac (1091965823399) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G015082FE.getD 2 dflt).l.lo = q11EdgeS005G015082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G015082FE.getD 2 dflt).l.lo = N3.frac (2654137029199) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G015082FE.getD 2 dflt).l.hi = q11EdgeS005G015082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G015082FE.getD 2 dflt).l.hi = N3.frac (1327068514993) (1099511627776) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G015082FE.getD 2 dflt).a.lo = q11EdgeS005G015082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G015082FE.getD 2 dflt).a.lo = N3.frac (1369514888593) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G015082FE.getD 2 dflt).a.hi = q11EdgeS005G015082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G015082FE.getD 2 dflt).a.hi = N3.frac (1369514888595) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (10735657533168224737165312 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-93160088013000 : Int) * (1327068514993 : Int) * (10735657533168224737165312 : Int) = (-15453727457003636259863625 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge575 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) = N3.frac (-15453727457003636259863625) (10735657533168224737165312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-93160088013000 : Int) * (2654137029199 : Int) * (21471315066336449474330624 : Int) = (-30907454904842648861448375 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) = N3.frac (-30907454904842648861448375) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-6437691320324109 : Int) * (1369514888595 : Int) * (3435410410613831915892899840 : Int) = (-1763302822272534119285527371 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi) = N3.frac (-1763302822272534119285527371) (3435410410613831915892899840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-6437691320324109 : Int) * (1369514888593 : Int) * (17177052053069159579464499200 : Int) = (-8816514111349795213786988637 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo) = N3.frac (-8816514111349795213786988637) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (10735657533168224737165312 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-15453727457003636259863625 : Int) * 3435410410613831915892899840 + (-1763302822272534119285527371 : Int) * 10735657533168224737165312) * (3435410410613831915892899840 : Int) = (-6708495608513697722441887371 : Int) * 10735657533168224737165312 * 3435410410613831915892899840 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)) = N3.frac (-6708495608513697722441887371) (3435410410613831915892899840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-30907454904842648861448375 : Int) * 17177052053069159579464499200 + (-8816514111349795213786988637 : Int) * 21471315066336449474330624) * (17177052053069159579464499200 : Int) = (-33542478035223914302945688637 : Int) * 21471315066336449474330624 * 17177052053069159579464499200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)) = N3.frac (-33542478035223914302945688637) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G015082F03.g.lo = N3.frac (3655025053345) (1099511627776) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G015082F03.g.hi = N3.frac (456878131669) (137438953472) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G015082F03.l.lo = N3.frac (3208944151267) (2199023255552) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G015082F03.l.hi = N3.frac (3208944151269) (2199023255552) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G015082F03.a.lo = N3.frac (725620296141) (549755813888) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G015082F03.a.hi = N3.frac (362810148071) (274877906944) := by simp only [q11EdgeS005G015082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G015082FE.getD 3 dflt).g.lo = q11EdgeS005G015082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G015082FE.getD 3 dflt).g.lo = N3.frac (3655025053345) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G015082FE.getD 3 dflt).g.hi = q11EdgeS005G015082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G015082FE.getD 3 dflt).g.hi = N3.frac (456878131669) (137438953472) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G015082FE.getD 3 dflt).l.lo = q11EdgeS005G015082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G015082FE.getD 3 dflt).l.lo = N3.frac (3208944151267) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G015082FE.getD 3 dflt).l.hi = q11EdgeS005G015082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G015082FE.getD 3 dflt).l.hi = N3.frac (3208944151269) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G015082FE.getD 3 dflt).a.lo = q11EdgeS005G015082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G015082FE.getD 3 dflt).a.lo = N3.frac (725620296141) (549755813888) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G015082FE.getD 3 dflt).a.hi = q11EdgeS005G015082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G015082FE.getD 3 dflt).a.hi = N3.frac (362810148071) (274877906944) := hBridge617.trans hBridge606
  have hInt619 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-93160088013000 : Int) * (3208944151269 : Int) * (21471315066336449474330624 : Int) = (-37368189945127703204812125 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) = N3.frac (-37368189945127703204812125) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-93160088013000 : Int) * (3208944151267 : Int) * (21471315066336449474330624 : Int) = (-37368189945104413182808875 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) = N3.frac (-37368189945104413182808875) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-6437691320324109 : Int) * (362810148071 : Int) * (4294263013267289894866124800 : Int) = (-2335659741162181478001143739 : Int) * 15622437834344200 * 274877906944 := by decide +kernel
  have hBridge633 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi) = N3.frac (-2335659741162181478001143739) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-6437691320324109 : Int) * (725620296141 : Int) * (8588526026534579789732249600 : Int) = (-4671319482317925264681963369 : Int) * 15622437834344200 * 549755813888 := by decide +kernel
  have hBridge638 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo) = N3.frac (-4671319482317925264681963369) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-37368189945127703204812125 : Int) * 4294263013267289894866124800 + (-2335659741162181478001143739 : Int) * 21471315066336449474330624) * (4294263013267289894866124800 : Int) = (-9809297730187722118963568739 : Int) * 21471315066336449474330624 * 4294263013267289894866124800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)) = N3.frac (-9809297730187722118963568739) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-37368189945104413182808875 : Int) * 8588526026534579789732249600 + (-4671319482317925264681963369 : Int) * 21471315066336449474330624) * (8588526026534579789732249600 : Int) = (-19618595460359690537805513369 : Int) * 21471315066336449474330624 * 8588526026534579789732249600 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)) = N3.frac (-19618595460359690537805513369) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G015082F04.g.lo = N3.frac (5375347332001) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G015082F04.g.hi = N3.frac (5375347332011) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G015082F04.l.lo = N3.frac (3657888233239) (2199023255552) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G015082F04.l.hi = N3.frac (1828944116621) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G015082F04.a.lo = N3.frac (1502987443249) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G015082F04.a.hi = N3.frac (1502987443251) (1099511627776) := by simp only [q11EdgeS005G015082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G015082FE.getD 4 dflt).g.lo = q11EdgeS005G015082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G015082FE.getD 4 dflt).g.lo = N3.frac (5375347332001) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G015082FE.getD 4 dflt).g.hi = q11EdgeS005G015082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G015082FE.getD 4 dflt).g.hi = N3.frac (5375347332011) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G015082FE.getD 4 dflt).l.lo = q11EdgeS005G015082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G015082FE.getD 4 dflt).l.lo = N3.frac (3657888233239) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G015082FE.getD 4 dflt).l.hi = q11EdgeS005G015082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G015082FE.getD 4 dflt).l.hi = N3.frac (1828944116621) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G015082FE.getD 4 dflt).a.lo = q11EdgeS005G015082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G015082FE.getD 4 dflt).a.lo = N3.frac (1502987443249) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G015082FE.getD 4 dflt).a.hi = q11EdgeS005G015082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G015082FE.getD 4 dflt).a.hi = N3.frac (1502987443251) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (10735657533168224737165312 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-93160088013000 : Int) * (1828944116621 : Int) * (10735657533168224737165312 : Int) = (-21298074359408862020509125 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.hi) = N3.frac (-21298074359408862020509125) (10735657533168224737165312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-93160088013000 : Int) * (3657888233239 : Int) * (21471315066336449474330624 : Int) = (-42596148718782789008013375 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.lo) = N3.frac (-42596148718782789008013375) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-6437691320324109 : Int) * (1502987443251 : Int) * (17177052053069159579464499200 : Int) = (-9675769217973087038564638359 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.hi) = N3.frac (-9675769217973087038564638359) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-6437691320324109 : Int) * (1502987443249 : Int) * (17177052053069159579464499200 : Int) = (-9675769217960211655923990141 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.lo) = N3.frac (-9675769217960211655923990141) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (10735657533168224737165312 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-21298074359408862020509125 : Int) * 17177052053069159579464499200 + (-9675769217973087038564638359 : Int) * 10735657533168224737165312) * (17177052053069159579464499200 : Int) = (-43752688193027266271379238359 : Int) * 10735657533168224737165312 * 17177052053069159579464499200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.hi)) = N3.frac (-43752688193027266271379238359) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-42596148718782789008013375 : Int) * 17177052053069159579464499200 + (-9675769217960211655923990141 : Int) * 21471315066336449474330624) * (17177052053069159579464499200 : Int) = (-43752688192986442862334690141 : Int) * 21471315066336449474330624 * 17177052053069159579464499200 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.lo)) = N3.frac (-43752688192986442862334690141) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G015082E0.g.lo = N3.frac (5726618805) (68719476736) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G015082E0.g.hi = N3.frac (91625900885) (1099511627776) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G015082E0.l.lo = N3.frac (127037856327) (549755813888) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G015082E0.l.hi = N3.frac (508151425313) (2199023255552) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G015082E0.a.lo = N3.frac (614462616723) (1099511627776) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G015082E0.a.hi = N3.frac (614462616725) (1099511627776) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-93160088013000 : Int) * (508151425313 : Int) * (21471315066336449474330624 : Int) = (-5917428938261309509133625 : Int) * 78112189171721 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) = N3.frac (-5917428938261309509133625) (21471315066336449474330624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-93160088013000 : Int) * (127037856327 : Int) * (5367828766584112368582656 : Int) = (-1479357234550771113531375 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge712 : (q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) = N3.frac (-1479357234550771113531375) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (687082082122766383178579968 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-6437691320324109 : Int) * (614462616725 : Int) * (687082082122766383178579968 : Int) = (-158228826174166887649764921 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi) = N3.frac (-158228826174166887649764921) (687082082122766383178579968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-6437691320324109 : Int) * (614462616723 : Int) * (17177052053069159579464499200 : Int) = (-3955720654341296808603474807 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo) = N3.frac (-3955720654341296808603474807) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (21471315066336449474330624 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (687082082122766383178579968 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (687082082122766383178579968 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-5917428938261309509133625 : Int) * 687082082122766383178579968 + (-158228826174166887649764921 : Int) * 21471315066336449474330624) * (687082082122766383178579968 : Int) = (-347586552198528791942040921 : Int) * 21471315066336449474330624 * 687082082122766383178579968 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)) = N3.frac (-347586552198528791942040921) (687082082122766383178579968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-1479357234550771113531375 : Int) * 17177052053069159579464499200 + (-3955720654341296808603474807 : Int) * 5367828766584112368582656) * (17177052053069159579464499200 : Int) = (-8689663804903764371903874807 : Int) * 5367828766584112368582656 * 17177052053069159579464499200 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)) = N3.frac (-8689663804903764371903874807) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G015082E2.g.lo = N3.frac (-370025626675) (1099511627776) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G015082E2.g.hi = N3.frac (-185012813283) (549755813888) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G015082E2.l.lo = N3.frac (294113393673) (549755813888) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G015082E2.l.hi = N3.frac (294113393713) (549755813888) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G015082E2.a.lo = N3.frac (-983858743439) (1099511627776) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G015082E2.a.hi = N3.frac (-983858743437) (1099511627776) := by simp only [q11EdgeS005G015082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-93160088013000 : Int) * (294113393713 : Int) * (5367828766584112368582656 : Int) = (-3424953705513150107783625 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.hi) = N3.frac (-3424953705513150107783625) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-93160088013000 : Int) * (294113393673 : Int) * (5367828766584112368582656 : Int) = (-3424953705047349667718625 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge748 : (q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.lo) = N3.frac (-3424953705047349667718625) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-6437691320324109 : Int) * (-983858743437 : Int) * (17177052053069159579464499200 : Int) = (6333778893049359340316622633 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.hi) = N3.frac (6333778893049359340316622633) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-6437691320324109 : Int) * (-983858743439 : Int) * (17177052053069159579464499200 : Int) = (6333778893062234722957270851 : Int) * 15622437834344200 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.lo) = N3.frac (6333778893062234722957270851) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-3424953705513150107783625 : Int) * 17177052053069159579464499200 + (6333778893049359340316622633 : Int) * 5367828766584112368582656) * (17177052053069159579464499200 : Int) = (-4626072964592721004590977367 : Int) * 5367828766584112368582656 * 17177052053069159579464499200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.hi)) = N3.frac (-4626072964592721004590977367) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-3424953705047349667718625 : Int) * 17177052053069159579464499200 + (6333778893062234722957270851 : Int) * 5367828766584112368582656) * (17177052053069159579464499200 : Int) = (-4626072963089284213742329149 : Int) * 5367828766584112368582656 * 17177052053069159579464499200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.lo)) = N3.frac (-4626072963089284213742329149) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-1363201776719481777119213871 : Int) * 8588526026534579789732249600 - (-1995645372162977957540055291 : Int) * 4294263013267289894866124800) * (8588526026534579789732249600 : Int) = (-730758181275985596698372451 : Int) * 4294263013267289894866124800 * 8588526026534579789732249600 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))) = N3.frac (-730758181275985596698372451) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (42942630132672898948661248 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-2726403553306759744100553633 : Int) * 42942630132672898948661248 - (-9978226860893658288308397 : Int) * 8588526026534579789732249600) * (8588526026534579789732249600 : Int) = (-730758181128028086438874233 : Int) * 8588526026534579789732249600 * 42942630132672898948661248 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))) = N3.frac (-730758181128028086438874233) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-730758181275985596698372451 : Int) * (268391438329205618429132800000000000000 : Int) = (-1705102422977299725629535719 : Int) * 93750000000 * 8588526026534579789732249600 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)))) = N3.frac (-1705102422977299725629535719) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-730758181128028086438874233 : Int) * (268391438329205618429132800000000000000 : Int) = (-1705102422632065535024039877 : Int) * 93750000000 * 8588526026534579789732249600 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)))) = N3.frac (-1705102422632065535024039877) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 268391438329205618429132800000000000000 + (-1705102422977299725629535719 : Int) * 1) * (268391438329205618429132800000000000000 : Int) = (-1705102422977299725629535719 : Int) * 1 * 268391438329205618429132800000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) = N3.frac (-1705102422977299725629535719) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 268391438329205618429132800000000000000 + (-1705102422632065535024039877 : Int) * 1) * (268391438329205618429132800000000000000 : Int) = (-1705102422632065535024039877 : Int) * 1 * 268391438329205618429132800000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) = N3.frac (-1705102422632065535024039877) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (42942630132672898948661248 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-9978226860893658288308397 : Int) * 8588526026534579789732249600 - (-1353917195656590362095295841 : Int) * 42942630132672898948661248) * (8588526026534579789732249600 : Int) = (-641728176522141295566383559 : Int) * 42942630132672898948661248 * 8588526026534579789732249600 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))) = N3.frac (-641728176522141295566383559) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (171770520530691595794644992 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-1995645372162977957540055291 : Int) * 171770520530691595794644992 - (-27078343913446881244338399 : Int) * 8588526026534579789732249600) * (8588526026534579789732249600 : Int) = (-641728176490633895323135341 : Int) * 8588526026534579789732249600 * 171770520530691595794644992 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))) = N3.frac (-641728176490633895323135341) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-641728176522141295566383559 : Int) * (1 : Int) = (0 : Int) * 1 * 8588526026534579789732249600 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-641728176490633895323135341 : Int) * (1 : Int) = (0 : Int) * 1 * 8588526026534579789732249600 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-1705102422977299725629535719 : Int) * 1 + (0 : Int) * 268391438329205618429132800000000000000) * (268391438329205618429132800000000000000 : Int) = (-1705102422977299725629535719 : Int) * 268391438329205618429132800000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) = N3.frac (-1705102422977299725629535719) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-1705102422632065535024039877 : Int) * 1 + (0 : Int) * 268391438329205618429132800000000000000) * (268391438329205618429132800000000000000 : Int) = (-1705102422632065535024039877 : Int) * 268391438329205618429132800000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) = N3.frac (-1705102422632065535024039877) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (171770520530691595794644992 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-27078343913446881244338399 : Int) * 8588526026534579789732249600 - (-827363903532498977061047703 : Int) * 171770520530691595794644992) * (8588526026534579789732249600 : Int) = (-526553292139845085155872247 : Int) * 171770520530691595794644992 * 8588526026534579789732249600 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))) = N3.frac (-526553292139845085155872247) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (2147131506633644947433062400 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-1353917195656590362095295841 : Int) * 2147131506633644947433062400 - (-206840975887063169295667953 : Int) * 8588526026534579789732249600) * (8588526026534579789732249600 : Int) = (-526553292108337684912624029 : Int) * 8588526026534579789732249600 * 2147131506633644947433062400 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))) = N3.frac (-526553292108337684912624029) (8588526026534579789732249600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (42942630132672898948661248000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-526553292139845085155872247 : Int) * (42942630132672898948661248000000000000 : Int) = (-756149176801800787270443568989953497 : Int) * 15000000000 * 8588526026534579789732249600 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)))) = N3.frac (-756149176801800787270443568989953497) (42942630132672898948661248000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (42942630132672898948661248000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-526553292108337684912624029 : Int) * (42942630132672898948661248000000000000 : Int) = (-756149176756555044602539779324317779 : Int) * 15000000000 * 8588526026534579789732249600 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)))) = N3.frac (-756149176756555044602539779324317779) (42942630132672898948661248000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (42942630132672898948661248000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (1073565753316822473716531200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-1705102422977299725629535719 : Int) * 42942630132672898948661248000000000000 + (-756149176801800787270443568989953497 : Int) * 268391438329205618429132800000000000000) * (1073565753316822473716531200000000000000 : Int) = (-18903729426865429373670288127266980301 : Int) * 268391438329205618429132800000000000000 * 42942630132672898948661248000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) = N3.frac (-18903729426865429373670288127266980301) (1073565753316822473716531200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (42942630132672898948661248000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (1073565753316822473716531200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-1705102422632065535024039877 : Int) * 42942630132672898948661248000000000000 + (-756149176756555044602539779324317779 : Int) * 268391438329205618429132800000000000000) * (1073565753316822473716531200000000000000 : Int) = (-18903729425734285805591756623204103983 : Int) * 268391438329205618429132800000000000000 * 42942630132672898948661248000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) = N3.frac (-18903729425734285805591756623204103983) (1073565753316822473716531200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (2147131506633644947433062400 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-206840975887063169295667953 : Int) * 858852602653457978973224960 - (-43559631802005254087792631 : Int) * 2147131506633644947433062400) * (4294263013267289894866124800 : Int) = (-195883792764100068152372751 : Int) * 2147131506633644947433062400 * 858852602653457978973224960 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))) = N3.frac (-195883792764100068152372751) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (2147131506633644947433062400 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-827363903532498977061047703 : Int) * 8588526026534579789732249600 - (-435596318035806240999550419 : Int) * 8588526026534579789732249600) * (2147131506633644947433062400 : Int) = (-97941896374173184015374321 : Int) * 8588526026534579789732249600 * 8588526026534579789732249600 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))) = N3.frac (-97941896374173184015374321) (2147131506633644947433062400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-195883792764100068152372751 : Int) * (536782876658411236858265600000000000000 : Int) = (-13512007514286953588333977729914273093 : Int) * 375000000000 * 4294263013267289894866124800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)))) = N3.frac (-13512007514286953588333977729914273093) (536782876658411236858265600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (2147131506633644947433062400 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-97941896374173184015374321 : Int) * (268391438329205618429132800000000000000 : Int) = (-6756003756600133949367273005903676603 : Int) * 375000000000 * 2147131506633644947433062400 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)))) = N3.frac (-6756003756600133949367273005903676603) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (1073565753316822473716531200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (1073565753316822473716531200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-18903729426865429373670288127266980301 : Int) * 536782876658411236858265600000000000000 + (-13512007514286953588333977729914273093 : Int) * 1073565753316822473716531200000000000000) * (1073565753316822473716531200000000000000 : Int) = (-45927744455439336550338243587095526487 : Int) * 1073565753316822473716531200000000000000 * 536782876658411236858265600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) = N3.frac (-45927744455439336550338243587095526487) (1073565753316822473716531200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (1073565753316822473716531200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (214713150663364494743306240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-18903729425734285805591756623204103983 : Int) * 268391438329205618429132800000000000000 + (-6756003756600133949367273005903676603 : Int) * 1073565753316822473716531200000000000000) * (214713150663364494743306240000000000000 : Int) = (-9185548890426964320612169729363762079 : Int) * 1073565753316822473716531200000000000000 * 268391438329205618429132800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) = N3.frac (-9185548890426964320612169729363762079) (214713150663364494743306240000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-435596318035806240999550419 : Int) * 17177052053069159579464499200 - (-375946842483907189461279483 : Int) * 8588526026534579789732249600) * (3435410410613831915892899840 : Int) = (-99049158717541058507564271 : Int) * 8588526026534579789732249600 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))) = N3.frac (-99049158717541058507564271) (3435410410613831915892899840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-43559631802005254087792631 : Int) * 17177052053069159579464499200 - (-375946842515414589704527701 : Int) * 858852602653457978973224960) * (17177052053069159579464499200 : Int) = (-495245793524690492051324919 : Int) * 858852602653457978973224960 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))) = N3.frac (-495245793524690492051324919) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (8588526026534579789732249600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-99049158717541058507564271 : Int) * (8588526026534579789732249600000000000 : Int) = (-172249255004577034907894966824262609 : Int) * 7500000000 * 3435410410613831915892899840 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)))) = N3.frac (-172249255004577034907894966824262609) (8588526026534579789732249600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (42942630132672898948661248000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-495245793524690492051324919 : Int) * (42942630132672898948661248000000000000 : Int) = (-861246274913300675502848069783411401 : Int) * 7500000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)))) = N3.frac (-861246274913300675502848069783411401) (42942630132672898948661248000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (1073565753316822473716531200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (8588526026534579789732249600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-45927744455439336550338243587095526487 : Int) * 8588526026534579789732249600000000000 + (-172249255004577034907894966824262609 : Int) * 1073565753316822473716531200000000000000) * (268391438329205618429132800000000000000 : Int) = (-16864725332752866478456278610032088153 : Int) * 1073565753316822473716531200000000000000 * 8588526026534579789732249600000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))))) = N3.frac (-16864725332752866478456278610032088153) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (214713150663364494743306240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (42942630132672898948661248000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (53678287665841123685826560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-9185548890426964320612169729363762079 : Int) * 42942630132672898948661248000000000000 + (-861246274913300675502848069783411401 : Int) * 214713150663364494743306240000000000000) * (53678287665841123685826560000000000000 : Int) = (-3372945066248366924531602519570204771 : Int) * 214713150663364494743306240000000000000 * 42942630132672898948661248000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))))) = N3.frac (-3372945066248366924531602519570204771) (53678287665841123685826560000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (134195719164602809214566400 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-375946842515414589704527701 : Int) * 17177052053069159579464499200 - (-164663998543280339666191317 : Int) * 17177052053069159579464499200) * (134195719164602809214566400 : Int) = (-1650647218532298828424503 : Int) * 17177052053069159579464499200 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo))) = N3.frac (-1650647218532298828424503) (134195719164602809214566400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-375946842483907189461279483 : Int) * 3435410410613831915892899840 - (-32932799718683951502407907 : Int) * 17177052053069159579464499200) * (4294263013267289894866124800 : Int) = (-52820710972621857987309987 : Int) * 17177052053069159579464499200 * 3435410410613831915892899840 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi))) = N3.frac (-52820710972621857987309987) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (134195719164602809214566400 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (4193616223893837787955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-1650647218532298828424503 : Int) * (4193616223893837787955200000000000000 : Int) = (-44245434470416714057019129237338031 : Int) * 93750000000 * 134195719164602809214566400 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)))) = N3.frac (-44245434470416714057019129237338031) (4193616223893837787955200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (134195719164602809214566400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-52820710972621857987309987 : Int) * (134195719164602809214566400000000000000 : Int) = (-1415853902506201140858733663393496699 : Int) * 93750000000 * 4294263013267289894866124800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)))) = N3.frac (-1415853902506201140858733663393496699) (134195719164602809214566400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (4193616223893837787955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-16864725332752866478456278610032088153 : Int) * 4193616223893837787955200000000000000 + (-44245434470416714057019129237338031 : Int) * 268391438329205618429132800000000000000) * (268391438329205618429132800000000000000 : Int) = (-19696433138859536178105502881221722137 : Int) * 268391438329205618429132800000000000000 * 4193616223893837787955200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo))))) = N3.frac (-19696433138859536178105502881221722137) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (53678287665841123685826560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (134195719164602809214566400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-3372945066248366924531602519570204771 : Int) * 134195719164602809214566400000000000000 + (-1415853902506201140858733663393496699 : Int) * 53678287665841123685826560000000000000) * (268391438329205618429132800000000000000 : Int) = (-19696433136254236904375479924638017253 : Int) * 53678287665841123685826560000000000000 * 134195719164602809214566400000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi))))) = N3.frac (-19696433136254236904375479924638017253) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (268391438329205618429132800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-32932799718683951502407907 : Int) * 268391438329205618429132800 - (-3330101930010273680564523 : Int) * 3435410410613831915892899840) * (17177052053069159579464499200 : Int) = (48462524927237758044089937 : Int) * 3435410410613831915892899840 * 268391438329205618429132800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo))) = N3.frac (48462524927237758044089937) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (1717705205306915957946449920 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-164663998543280339666191317 : Int) * 1717705205306915957946449920 - (-21312654706577113028057769 : Int) * 17177052053069159579464499200) * (17177052053069159579464499200 : Int) = (48462548522490790614386373 : Int) * 17177052053069159579464499200 * 1717705205306915957946449920 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi))) = N3.frac (48462548522490790614386373) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (48462524927237758044089937 : Int) * (536782876658411236858265600000000000000 : Int) = (1514453903960025763902064611901970021 : Int) * 93750000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)))) = N3.frac (1514453903960025763902064611901970021) (536782876658411236858265600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (48462548522490790614386373 : Int) * (536782876658411236858265600000000000000 : Int) = (1514454641311683023858743892711871209 : Int) * 93750000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)))) = N3.frac (1514454641311683023858743892711871209) (536782876658411236858265600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-19696433138859536178105502881221722137 : Int) * 536782876658411236858265600000000000000 + (1514453903960025763902064611901970021 : Int) * 268391438329205618429132800000000000000) * (536782876658411236858265600000000000000 : Int) = (-37878412373759046592308941150541474253 : Int) * 268391438329205618429132800000000000000 * 536782876658411236858265600000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo))))) = N3.frac (-37878412373759046592308941150541474253) (536782876658411236858265600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-19696433136254236904375479924638017253 : Int) * 536782876658411236858265600000000000000 + (1514454641311683023858743892711871209 : Int) * 268391438329205618429132800000000000000) * (536782876658411236858265600000000000000 : Int) = (-37878411631196790784892215956564163297 : Int) * 268391438329205618429132800000000000000 * 536782876658411236858265600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi))))) = N3.frac (-37878411631196790784892215956564163297) (536782876658411236858265600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (1717705205306915957946449920 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-21312654706577113028057769 : Int) * 17177052053069159579464499200 - (-484177080574187511853207053 : Int) * 1717705205306915957946449920) * (17177052053069159579464499200 : Int) = (271050533508416381572629363 : Int) * 1717705205306915957946449920 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))) = N3.frac (271050533508416381572629363) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (268391438329205618429132800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-3330101930010273680564523 : Int) * 17177052053069159579464499200 - (-484177081388239651405655271 : Int) * 268391438329205618429132800) * (17177052053069159579464499200 : Int) = (271050557867582135849525799 : Int) * 268391438329205618429132800 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))) = N3.frac (271050557867582135849525799) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (271050533508416381572629363 : Int) * (536782876658411236858265600000000000000 : Int) = (8470329172047661746308528799892456879 : Int) * 93750000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo)))) = N3.frac (8470329172047661746308528799892456879) (536782876658411236858265600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (271050557867582135849525799 : Int) * (536782876658411236858265600000000000000 : Int) = (8470329933271591559341820506800158067 : Int) * 93750000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi)))) = N3.frac (8470329933271591559341820506800158067) (536782876658411236858265600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-37878412373759046592308941150541474253 : Int) * 536782876658411236858265600000000000000 + (8470329172047661746308528799892456879 : Int) * 536782876658411236858265600000000000000) * (268391438329205618429132800000000000000 : Int) = (-14704041600855692423000206175324508687 : Int) * 536782876658411236858265600000000000000 * 536782876658411236858265600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))))) = N3.frac (-14704041600855692423000206175324508687) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (536782876658411236858265600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (53678287665841123685826560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-37878411631196790784892215956564163297 : Int) * 536782876658411236858265600000000000000 + (8470329933271591559341820506800158067 : Int) * 536782876658411236858265600000000000000) * (53678287665841123685826560000000000000 : Int) = (-2940808169792519922555039544976400523 : Int) * 536782876658411236858265600000000000000 * 536782876658411236858265600000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))))) = N3.frac (-2940808169792519922555039544976400523) (53678287665841123685826560000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-12978557126189467730178260799 : Int) * 8588526026534579789732249600 - (-7641598480922102734602993573 : Int) * 8588526026534579789732249600) * (4294263013267289894866124800 : Int) = (-2668479322633682497787633613 : Int) * 8588526026534579789732249600 * 8588526026534579789732249600 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo))) = N3.frac (-2668479322633682497787633613) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (16774464895575351151820800 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-1297855712549364538756173669 : Int) * 4294263013267289894866124800 - (-3820799240473586221762958841 : Int) * 858852602653457978973224960) * (16774464895575351151820800 : Int) = (-10423747352629829968819959 : Int) * 858852602653457978973224960 * 4294263013267289894866124800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi))) = N3.frac (-10423747352629829968819959) (16774464895575351151820800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-2668479322633682497787633613 : Int) * (268391438329205618429132800000000000000 : Int) = (-129785175061343430829496126285980335961 : Int) * 187500000000 * 4294263013267289894866124800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)))) = N3.frac (-129785175061343430829496126285980335961) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (16774464895575351151820800 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (1048404055973459446988800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-10423747352629829968819959 : Int) * (1048404055973459446988800000000000000 : Int) = (-506973340014893128342314179287282523 : Int) * 187500000000 * 16774464895575351151820800 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)))) = N3.frac (-506973340014893128342314179287282523) (1048404055973459446988800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 268391438329205618429132800000000000000 + (-129785175061343430829496126285980335961 : Int) * 1) * (268391438329205618429132800000000000000 : Int) = (-129785175061343430829496126285980335961 : Int) * 1 * 268391438329205618429132800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo))))) = N3.frac (-129785175061343430829496126285980335961) (268391438329205618429132800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (1048404055973459446988800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (1048404055973459446988800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 1048404055973459446988800000000000000 + (-506973340014893128342314179287282523 : Int) * 1) * (1048404055973459446988800000000000000 : Int) = (-506973340014893128342314179287282523 : Int) * 1 * 1048404055973459446988800000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi))))) = N3.frac (-506973340014893128342314179287282523) (1048404055973459446988800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (858852602653457978973224960 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (687082082122766383178579968 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-6708495608513697722441887371 : Int) * 858852602653457978973224960 - (-1297855712549364538756173669 : Int) * 3435410410613831915892899840) * (687082082122766383178579968 : Int) = (-303414551663247913483438539 : Int) * 3435410410613831915892899840 * 858852602653457978973224960 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo))) = N3.frac (-303414551663247913483438539) (687082082122766383178579968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-33542478035223914302945688637 : Int) * 8588526026534579789732249600 - (-12978557126189467730178260799 : Int) * 17177052053069159579464499200) * (17177052053069159579464499200 : Int) = (-7585363782844978842589167039 : Int) * 17177052053069159579464499200 * 8588526026534579789732249600 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi))) = N3.frac (-7585363782844978842589167039) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (687082082122766383178579968 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (68708208212276638317857996800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-303414551663247913483438539 : Int) * (68708208212276638317857996800000000000 : Int) = (-6595005302335184415600868229221368053 : Int) * 300000000000 * 687082082122766383178579968 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)))) = N3.frac (-6595005302335184415600868229221368053) (68708208212276638317857996800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (1717705205306915957946449920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-7585363782844978842589167039 : Int) * (1717705205306915957946449920000000000000 : Int) = (-164875132368489539939433682488067287553 : Int) * 300000000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)))) = N3.frac (-164875132368489539939433682488067287553) (1717705205306915957946449920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (68708208212276638317857996800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (8588526026534579789732249600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-129785175061343430829496126285980335961 : Int) * 68708208212276638317857996800000000000 + (-6595005302335184415600868229221368053 : Int) * 268391438329205618429132800000000000000) * (8588526026534579789732249600000000000000 : Int) = (-4977501264754887838493984569804041757377 : Int) * 268391438329205618429132800000000000000 * 68708208212276638317857996800000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo))))) = N3.frac (-4977501264754887838493984569804041757377) (8588526026534579789732249600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (1048404055973459446988800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (1717705205306915957946449920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (8588526026534579789732249600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-506973340014893128342314179287282523 : Int) * 1717705205306915957946449920000000000000 + (-164875132368489539939433682488067287553 : Int) * 1048404055973459446988800000000000000) * (8588526026534579789732249600000000000000 : Int) = (-4977501263244452207077406169161754866181 : Int) * 1048404055973459446988800000000000000 * 1717705205306915957946449920000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi))))) = N3.frac (-4977501263244452207077406169161754866181) (8588526026534579789732249600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-9809297730187722118963568739 : Int) * 17177052053069159579464499200 - (-33542478035223914302945688637 : Int) * 4294263013267289894866124800) * (17177052053069159579464499200 : Int) = (-5694712885526974172908586319 : Int) * 4294263013267289894866124800 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo))) = N3.frac (-5694712885526974172908586319) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-19618595460359690537805513369 : Int) * 3435410410613831915892899840 - (-6708495608513697722441887371 : Int) * 8588526026534579789732249600) * (17177052053069159579464499200 : Int) = (-5694712878150892463401589883 : Int) * 8588526026534579789732249600 * 3435410410613831915892899840 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi))) = N3.frac (-5694712878150892463401589883) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (8588526026534579789732249600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-5694712885526974172908586319 : Int) * (8588526026534579789732249600000000000000 : Int) = (-12694532034919138808203804476573123891 : Int) * 500000000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)))) = N3.frac (-12694532034919138808203804476573123891) (8588526026534579789732249600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (8588526026534579789732249600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-5694712878150892463401589883 : Int) * (8588526026534579789732249600000000000000 : Int) = (-12694532018476535390656290275742615087 : Int) * 500000000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)))) = N3.frac (-12694532018476535390656290275742615087) (8588526026534579789732249600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (8588526026534579789732249600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (8588526026534579789732249600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (2147131506633644947433062400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-4977501264754887838493984569804041757377 : Int) * 8588526026534579789732249600000000000000 + (-12694532034919138808203804476573123891 : Int) * 8588526026534579789732249600000000000000) * (2147131506633644947433062400000000000000 : Int) = (-1247548949197451744325547093570153720317 : Int) * 8588526026534579789732249600000000000000 * 8588526026534579789732249600000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo))))) = N3.frac (-1247548949197451744325547093570153720317) (2147131506633644947433062400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (8588526026534579789732249600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (8588526026534579789732249600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (2147131506633644947433062400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-4977501263244452207077406169161754866181 : Int) * 8588526026534579789732249600000000000000 + (-12694532018476535390656290275742615087 : Int) * 8588526026534579789732249600000000000000) * (2147131506633644947433062400000000000000 : Int) = (-1247548948815732185617015614859374370317 : Int) * 8588526026534579789732249600000000000000 * 8588526026534579789732249600000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi))))) = N3.frac (-1247548948815732185617015614859374370317) (2147131506633644947433062400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-43752688193027266271379238359 : Int) * 8588526026534579789732249600 - (-19618595460359690537805513369 : Int) * 17177052053069159579464499200) * (17177052053069159579464499200 : Int) = (-4515497272307885195768211621 : Int) * 17177052053069159579464499200 * 8588526026534579789732249600 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo))) = N3.frac (-4515497272307885195768211621) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-43752688192986442862334690141 : Int) * 4294263013267289894866124800 - (-9809297730187722118963568739 : Int) * 17177052053069159579464499200) * (3435410410613831915892899840 : Int) = (-903099454447110877296083037 : Int) * 17177052053069159579464499200 * 4294263013267289894866124800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi))) = N3.frac (-903099454447110877296083037) (3435410410613831915892899840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-4515497272307885195768211621 : Int) * (1 : Int) = (0 : Int) * 1 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-903099454447110877296083037 : Int) * (1 : Int) = (0 : Int) * 1 * 3435410410613831915892899840 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (2147131506633644947433062400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (2147131506633644947433062400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-1247548949197451744325547093570153720317 : Int) * 1 + (0 : Int) * 2147131506633644947433062400000000000000) * (2147131506633644947433062400000000000000 : Int) = (-1247548949197451744325547093570153720317 : Int) * 2147131506633644947433062400000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo))))) = N3.frac (-1247548949197451744325547093570153720317) (2147131506633644947433062400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (2147131506633644947433062400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (2147131506633644947433062400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-1247548948815732185617015614859374370317 : Int) * 1 + (0 : Int) * 2147131506633644947433062400000000000000) * (2147131506633644947433062400000000000000 : Int) = (-1247548948815732185617015614859374370317 : Int) * 2147131506633644947433062400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi))))) = N3.frac (-1247548948815732185617015614859374370317) (2147131506633644947433062400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-1363201776719481777119213871 : Int) * 17177052053069159579464499200 - (-484177080574187511853207053 : Int) * 4294263013267289894866124800) * (17177052053069159579464499200 : Int) = (-4968630026303739596623648431 : Int) * 4294263013267289894866124800 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))) = N3.frac (-4968630026303739596623648431) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-2726403553306759744100553633 : Int) * 17177052053069159579464499200 - (-484177081388239651405655271 : Int) * 8588526026534579789732249600) * (3435410410613831915892899840 : Int) = (-993726005045055967359090399 : Int) * 8588526026534579789732249600 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))) = N3.frac (-993726005045055967359090399) (3435410410613831915892899840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (687082082122766383178579968 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-347586552198528791942040921 : Int) * 17177052053069159579464499200 - (-4626072963089284213742329149 : Int) * 687082082122766383178579968) * (4294263013267289894866124800 : Int) = (-1015897710468483896202173469 : Int) * 687082082122766383178579968 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.lo))) = N3.frac (-1015897710468483896202173469) (4294263013267289894866124800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (107356575331682247371653120 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-8689663804903764371903874807 : Int) * 17177052053069159579464499200 - (-4626072964592721004590977367 : Int) * 17177052053069159579464499200) * (107356575331682247371653120 : Int) = (-25397442751944021045705609 : Int) * 17177052053069159579464499200 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.hi))) = N3.frac (-25397442751944021045705609) (107356575331682247371653120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-4968630026303739596623648431 : Int) * 4294263013267289894866124800 + (-1015897710468483896202173469 : Int) * 17177052053069159579464499200) * (17177052053069159579464499200 : Int) = (-9032220868177675181432342307 : Int) * 17177052053069159579464499200 * 4294263013267289894866124800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.lo)))) = N3.frac (-9032220868177675181432342307) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (107356575331682247371653120 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-993726005045055967359090399 : Int) * 107356575331682247371653120 + (-25397442751944021045705609 : Int) * 3435410410613831915892899840) * (3435410410613831915892899840 : Int) = (-1806444173107264640821669887 : Int) * 3435410410613831915892899840 * 107356575331682247371653120 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.hi)))) = N3.frac (-1806444173107264640821669887) (3435410410613831915892899840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (5119160429557907456000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-93160088013000 : Int) * (157148464642155793327314923 : Int) * (5119160429557907456000000000000000000 : Int) = (-14639964797171052256430496343648317999 : Int) * 78112189171721 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G015082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-14639964797171052256430496343648317999) (5119160429557907456000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (40953283436463259648000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-93160088013000 : Int) * (1257187716482548928405104471 : Int) * (40953283436463259648000000000000000000 : Int) = (-117119718316376748948798368236819806123 : Int) * 78112189171721 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G015082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-117119718316376748948798368236819806123) (40953283436463259648000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (4294263013267289894866124800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-3820799240473586221762958841 : Int) * 17177052053069159579464499200 - (-8689663804903764371903874807 : Int) * 4294263013267289894866124800) * (17177052053069159579464499200 : Int) = (-6593533156990580515147960557 : Int) * 4294263013267289894866124800 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo))) = N3.frac (-6593533156990580515147960557) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (8588526026534579789732249600 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (687082082122766383178579968 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-7641598480922102734602993573 : Int) * 687082082122766383178579968 - (-347586552198528791942040921 : Int) * 8588526026534579789732249600) * (17177052053069159579464499200 : Int) = (-6593533156880985670654964121 : Int) * 8588526026534579789732249600 * 687082082122766383178579968 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi))) = N3.frac (-6593533156880985670654964121) (17177052053069159579464499200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (5119160429557907456000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (2621010139933648617472000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-14639964797171052256430496343648317999 : Int) * 17177052053069159579464499200 + (-6593533156990580515147960557 : Int) * 5119160429557907456000000000000000000) * (2621010139933648617472000000000000000000 : Int) = (-8501755292342768409093067289111268893613 : Int) * 5119160429557907456000000000000000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)))) = N3.frac (-8501755292342768409093067289111268893613) (2621010139933648617472000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (40953283436463259648000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (2621010139933648617472000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-117119718316376748948798368236819806123 : Int) * 17177052053069159579464499200 + (-6593533156880985670654964121 : Int) * 40953283436463259648000000000000000000) * (2621010139933648617472000000000000000000 : Int) = (-8501755288422578740379187504564914857497 : Int) * 40953283436463259648000000000000000000 * 17177052053069159579464499200 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)))) = N3.frac (-8501755288422578740379187504564914857497) (2621010139933648617472000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (2621010139933648617472000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (2621010139933648617472000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-8501755292342768409093067289111268893613 : Int) * 1 + (0 : Int) * 2621010139933648617472000000000000000000) * (2621010139933648617472000000000000000000 : Int) = (-8501755292342768409093067289111268893613 : Int) * 2621010139933648617472000000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)))) + (0 : Rat)) = N3.frac (-8501755292342768409093067289111268893613) (2621010139933648617472000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (2621010139933648617472000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (2621010139933648617472000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-8501755288422578740379187504564914857497 : Int) * 1 + (0 : Int) * 2621010139933648617472000000000000000000) * (2621010139933648617472000000000000000000 : Int) = (-8501755288422578740379187504564914857497 : Int) * 2621010139933648617472000000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)))) + (0 : Rat)) = N3.frac (-8501755288422578740379187504564914857497) (2621010139933648617472000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (17177052053069159579464499200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (2621010139933648617472000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (1310505069966824308736000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-9032220868177675181432342307 : Int) * 2621010139933648617472000000000000000000 - (-8501755288422578740379187504564914857497 : Int) * 17177052053069159579464499200) * (1310505069966824308736000000000000000000 : Int) = (3561773879244120548364006112893419342811 : Int) * 17177052053069159579464499200 * 2621010139933648617472000000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.lo)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)))) + (0 : Rat))) = N3.frac (3561773879244120548364006112893419342811) (1310505069966824308736000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (3435410410613831915892899840 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (2621010139933648617472000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (1310505069966824308736000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-1806444173107264640821669887 : Int) * 2621010139933648617472000000000000000000 - (-8501755292342768409093067289111268893613 : Int) * 3435410410613831915892899840) * (1310505069966824308736000000000000000000 : Int) = (3561773881405734546029966457437104173369 : Int) * 3435410410613831915892899840 * 2621010139933648617472000000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.hi)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)))) + (0 : Rat))) = N3.frac (3561773881405734546029966457437104173369) (1310505069966824308736000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (268391438329205618429132800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (134195719164602809214566400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-14704041600855692423000206175324508687 : Int) * (134195719164602809214566400000000000000 : Int) = (-14704041600855692423000206175324508687 : Int) * 1 * 268391438329205618429132800000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo)))))) = N3.frac (-14704041600855692423000206175324508687) (134195719164602809214566400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (53678287665841123685826560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (26839143832920561842913280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-2940808169792519922555039544976400523 : Int) * (26839143832920561842913280000000000000 : Int) = (-2940808169792519922555039544976400523 : Int) * 1 * 53678287665841123685826560000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi)))))) = N3.frac (-2940808169792519922555039544976400523) (26839143832920561842913280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (1310505069966824308736000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (26839143832920561842913280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (83872324477876755759104000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((3561773879244120548364006112893419342811 : Int) * 26839143832920561842913280000000000000 - (-2940808169792519922555039544976400523 : Int) * 1310505069966824308736000000000000000000) * (83872324477876755759104000000000000000000 : Int) = (237143553802225339853280889803230089574279 : Int) * 1310505069966824308736000000000000000000 * 26839143832920561842913280000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.lo)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))))))) = N3.frac (237143553802225339853280889803230089574279) (83872324477876755759104000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (1310505069966824308736000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (134195719164602809214566400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (83872324477876755759104000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((3561773881405734546029966457437104173369 : Int) * 134195719164602809214566400000000000000 - (-14704041600855692423000206175324508687 : Int) * 1310505069966824308736000000000000000000) * (83872324477876755759104000000000000000000 : Int) = (237143554410501818710292982135552485024991 : Int) * 1310505069966824308736000000000000000000 * 134195719164602809214566400000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.hi)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))))))) = N3.frac (237143554410501818710292982135552485024991) (83872324477876755759104000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (83872324477876755759104000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (2147131506633644947433062400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((237143553802225339853280889803230089574279 : Int) * 2147131506633644947433062400000000000000 - (-1247548948815732185617015614859374370317 : Int) * 83872324477876755759104000000000000000000) * (1341957191646028092145664000000000000000000 : Int) = (4574014953845438053663128996138790414636589 : Int) * 83872324477876755759104000000000000000000 * 2147131506633644947433062400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.lo)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)))))) = N3.frac (4574014953845438053663128996138790414636589) (1341957191646028092145664000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (83872324477876755759104000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (2147131506633644947433062400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((237143554410501818710292982135552485024991 : Int) * 2147131506633644947433062400000000000000 - (-1247548949197451744325547093570153720317 : Int) * 83872324477876755759104000000000000000000) * (1341957191646028092145664000000000000000000 : Int) = (4574014963816436439568154647650185835597981 : Int) * 83872324477876755759104000000000000000000 * 2147131506633644947433062400000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.hi)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)))))) = N3.frac (4574014963816436439568154647650185835597981) (1341957191646028092145664000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (50908839157 : Int) * (137438953472 : Int) = (50908839157 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G015082FS48.d.lo) = N3.frac (50908839157) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (203635357503 : Int) * (549755813888 : Int) = (203635357503 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G015082FS48.d.hi) = N3.frac (203635357503) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((4574014953845438053663128996138790414636589 : Int) * 549755813888 - (203635357503 : Int) * 1341957191646028092145664000000000000000000) * (1341957191646028092145664000000000000000000 : Int) = (4076939842366520200763983277388790414636589 : Int) * 1341957191646028092145664000000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.lo)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G015082FS48.d.hi)) = N3.frac (4076939842366520200763983277388790414636589) (1341957191646028092145664000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((4574014963816436439568154647650185835597981 : Int) * 137438953472 - (50908839157 : Int) * 1341957191646028092145664000000000000000000) * (1341957191646028092145664000000000000000000 : Int) = (4076939854473398759333255022650185835597981 : Int) * 1341957191646028092145664000000000000000000 * 137438953472 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.hi)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G015082FS48.d.lo)) = N3.frac (4076939854473398759333255022650185835597981) (1341957191646028092145664000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G015082D.lo = N3.frac (4076939842366520200763983277388790414636589) (1341957191646028092145664000000000000000000) := by simp only [q11EdgeS005G015082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G015082D.hi = N3.frac (4076939854473398759333255022650185835597981) (1341957191646028092145664000000000000000000) := by simp only [q11EdgeS005G015082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (4076939842366520200763983277388790414636589 : Int) * 1341957191646028092145664000000000000000000 = (4076939842366520200763983277388790414636589 : Int) * 1341957191646028092145664000000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.lo)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G015082FS48.d.hi)) = q11EdgeS005G015082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (1341957191646028092145664000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (4076939854473398759333255022650185835597981 : Int) * 1341957191646028092145664000000000000000000 = (4076939854473398759333255022650185835597981 : Int) * 1341957191646028092145664000000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E2.l.hi) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E2.a.hi)))) - (((q11EdgeS005G015082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * q11EdgeS005G015082E0.l.lo) + (q11EdgeS005G015082Yp * q11EdgeS005G015082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 0 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 5 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 6 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 7 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082PE.getD 8 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 0 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 1 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 2 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 4 dflt).l.hi) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G015082Xp * (q11EdgeS005G015082FE.getD 3 dflt).l.lo) + (q11EdgeS005G015082Yp * (q11EdgeS005G015082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G015082FS48.d.lo)) = q11EdgeS005G015082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G015082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G015082C q11LiteralS005G015082S = q11EdgeS005G015082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G015082C q11LiteralS005G015082S q11EdgeS005G015082X q11EdgeS005G015082Y q11EdgeS005G015082PE q11EdgeS005G015082FE q11EdgeS005G015082E0 q11EdgeS005G015082E2 q11LiteralS005G015082FS48 q11EdgeS005G015082W
    q11EdgeS005G015082X_exact q11EdgeS005G015082Y_exact q11EdgeS005G015082PE_exact q11EdgeS005G015082FE_exact q11EdgeS005G015082E0_exact q11EdgeS005G015082E2_exact q11LiteralS005G015082FS48_exact q11EdgeS005G015082WCore_exact
theorem q11EdgeS005G015082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G015082C q11LiteralS005G015082S = (q11EdgeS005G015082W, q11EdgeS005G015082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G015082C q11LiteralS005G015082S q11EdgeS005G015082X q11EdgeS005G015082Y q11EdgeS005G015082Xp q11EdgeS005G015082Yp q11EdgeS005G015082PE q11EdgeS005G015082FE q11EdgeS005G015082E0 q11EdgeS005G015082E2 q11LiteralS005G015082FS48 q11EdgeS005G015082W q11EdgeS005G015082D
    q11EdgeS005G015082X_exact q11EdgeS005G015082Y_exact q11EdgeS005G015082Xp_exact q11EdgeS005G015082Yp_exact q11EdgeS005G015082PE_exact q11EdgeS005G015082FE_exact q11EdgeS005G015082E0_exact q11EdgeS005G015082E2_exact q11LiteralS005G015082FS48_exact q11EdgeS005G015082WCore_exact q11EdgeS005G015082DCore_exact
def q11EdgeS005G015082TAtanMagnitude : Rat := ((7287811 : Rat) / 5000000)
def q11EdgeS005G015082TAtanReduced : Rat := ((5000000 : Rat) / 7287811)
def q11EdgeS005G015082TAtanRatio : Rat := ((-1863433 : Rat) / 44151244)
def q11EdgeS005G015082TAtanDown : Rat := ((-46405629049 : Rat) / 1099511627776)
def q11EdgeS005G015082TAtanUp : Rat := ((-5800703631 : Rat) / 137438953472)
def q11EdgeS005G015082TAtanIndex : Nat := 3
theorem q11EdgeS005G015082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G015082T = q11EdgeS005G015082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G015082T = N3.frac (7287811) (5000000) := by simp only [q11LiteralS005G015082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (5000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 5000000 ≤ (7287811 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G015082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082TAtanMagnitude = N3.frac (7287811) (5000000) := by simp only [q11EdgeS005G015082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7287811 : Int) * 5000000 = (7287811 : Int) * 5000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G015082T = q11EdgeS005G015082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G015082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082TAtanMagnitude = q11EdgeS005G015082TAtanReduced := by
  have hBridge1 : q11EdgeS005G015082TAtanMagnitude = N3.frac (7287811) (5000000) := by simp only [q11EdgeS005G015082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G015082TAtanReduced = N3.frac (5000000) (7287811) := by simp only [q11EdgeS005G015082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (5000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 5000000 < (7287811 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G015082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 5000000 * (7287811 : Int) = (5000000 : Int) * 1 * (7287811 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G015082TAtanMagnitude) = N3.frac (5000000) (7287811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G015082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G015082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G015082TAtanMagnitude) = N3.frac (5000000) (7287811) := hBridge14.trans hBridge13
  have hInt16 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5000000 : Int) * 7287811 = (5000000 : Int) * 7287811 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G015082TAtanMagnitude) = q11EdgeS005G015082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G015082TAtanIndex_exact : atIdx q11EdgeS005G015082TAtanReduced = q11EdgeS005G015082TAtanIndex := by
  have hBridge1 : q11EdgeS005G015082TAtanReduced = N3.frac (5000000) (7287811) := by simp only [q11EdgeS005G015082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (7287811 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 7287811 ≤ (5000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (7287811 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 7287811 ≤ (5000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (7287811 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 7287811 ≤ (5000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G015082TAtanIndex]
theorem q11EdgeS005G015082TAtanRatio_exact : (q11EdgeS005G015082TAtanReduced - (q11EdgeS005G015082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082TAtanReduced * ((q11EdgeS005G015082TAtanIndex : Rat) / 4)) = q11EdgeS005G015082TAtanRatio := by
  have hBridge1 : q11EdgeS005G015082TAtanReduced = N3.frac (5000000) (7287811) := by simp only [q11EdgeS005G015082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G015082TAtanRatio = N3.frac (-1863433) (44151244) := by simp only [q11EdgeS005G015082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G015082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G015082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G015082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G015082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (29151244 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((5000000 : Int) * 4 - (3 : Int) * 7287811) * (29151244 : Int) = (-1863433 : Int) * 7287811 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G015082TAtanReduced - ((q11EdgeS005G015082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-1863433) (29151244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5000000 : Int) * (3 : Int) * (7287811 : Int) = (3750000 : Int) * 7287811 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G015082TAtanReduced * ((q11EdgeS005G015082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (3750000) (7287811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7287811 + (3750000 : Int) * 1) * (7287811 : Int) = (11037811 : Int) * 1 * 7287811 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G015082TAtanReduced * ((q11EdgeS005G015082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (11037811) (7287811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29151244 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7287811 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44151244 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (11037811 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-1863433 : Int) * 7287811 * (44151244 : Int) = (-1863433 : Int) * 29151244 * (11037811 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G015082TAtanReduced - ((q11EdgeS005G015082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082TAtanReduced * ((q11EdgeS005G015082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1863433) (44151244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (44151244 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (44151244 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1863433 : Int) * 44151244 = (-1863433 : Int) * 44151244 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082TAtanReduced - ((q11EdgeS005G015082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082TAtanReduced * ((q11EdgeS005G015082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082TAtanDown_exact : rdn q11EdgeS005G015082TAtanRatio = q11EdgeS005G015082TAtanDown := by
  have hBridge1 : q11EdgeS005G015082TAtanRatio = N3.frac (-1863433) (44151244) := by simp only [q11EdgeS005G015082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (44151244 : Nat) := by decide +kernel
  have hInt3 : (-46405629049 : Int) * 44151244 ≤ (-1863433 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1863433 : Int) * 1099511627776 < ((-46405629049 : Int)+1) * 44151244 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G015082TAtanRatio * (1099511627776 : Rat)⌋ = (-46405629049 : Int) := N3.floor_mul (-46405629049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G015082TAtanRatio) = N3.frac (-46405629049) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-46405629049 : Int) * 1099511627776 = (-46405629049 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G015082TAtanRatio) = q11EdgeS005G015082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G015082TAtanUp_exact : rup q11EdgeS005G015082TAtanRatio = q11EdgeS005G015082TAtanUp := by
  have hBridge1 : q11EdgeS005G015082TAtanRatio = N3.frac (-1863433) (44151244) := by simp only [q11EdgeS005G015082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G015082TAtanRatio) = N3.frac (1863433) (44151244) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1863433) (44151244))
  have hInt3 : 0 < (44151244 : Nat) := by decide +kernel
  have hInt4 : (46405629048 : Int) * 44151244 ≤ (1863433 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (1863433 : Int) * 1099511627776 < ((46405629048 : Int)+1) * 44151244 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G015082TAtanRatio) * (1099511627776 : Rat)⌋ = (46405629048 : Int) := N3.floor_mul (46405629048 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G015082TAtanRatio) = N3.frac (-46405629048) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082TAtanUp = N3.frac (-5800703631) (137438953472) := by simp only [q11EdgeS005G015082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-46405629048 : Int) * 137438953472 = (-5800703631 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G015082TAtanRatio) = q11EdgeS005G015082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G015082TAtanH0 : Rat := ((8942188717478207613406519671765941806966526859030611000103725264997302369031744451508116967470613000068545608500573766120053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G015082TAtanH1 : Rat := ((2464431599074857556322642241584502931893206364464224548869254701669514826478791151503408447660804987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G015082TAtanH2 : Rat := ((1222869248758903980278276477241967957526419517881724962660581920245106611093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G015082TAtanH3 : Rat := ((144488492420106302161341241948528054914520788544735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G015082TAtanH4 : Rat := ((13278802674094020387968327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G015082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082TAtanP1 : Rat := ((2153482407433392644401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G015082TAtanP2 : Rat := ((4637486479125120519269350290634891636648801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G015082TAtanP3 : Rat := ((9986745547506172318563169211996545998722062982749309711116013201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G015082TAtanP4 : Rat := ((21506280844068306873729797008210292438564617559360973396998383745291173153077814737601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G015082TAtanP5 : Rat := ((46313397447022873085095622179942621246111229195022188809595736855161852004838507903965046186862267316822001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G015082TAtanP6 : Rat := ((99735086630634357506107001548307623919478670120924767034707953053854362109392136214552736893804878318903613921240448884806266401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G015082TAtanH6_exact : hsum (-q11EdgeS005G015082TAtanDown ^ 2) 6 0 = q11EdgeS005G015082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G015082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G015082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G015082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G015082TAtanH5_exact : hsum (-q11EdgeS005G015082TAtanDown ^ 2) 5 1 = q11EdgeS005G015082TAtanH5 := by
  have hBridge1 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (-2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-2153482407433392644401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH6)) = q11EdgeS005G015082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G015082TAtanDown ^ 2) 5 0 q11EdgeS005G015082TAtanH6 q11EdgeS005G015082TAtanH5
    q11EdgeS005G015082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_dd0fe9b5ea0c3591 : q11EdgeS005G015082TAtanH4 = N3.frac (13278802674094020387968327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanH4_exact : hsum (-q11EdgeS005G015082TAtanDown ^ 2) 4 2 = q11EdgeS005G015082TAtanH4 := by
  have hBridge1 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (-2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-2153482407433392644401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2153482407433392644401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH5) = N3.frac (-2153482407433392644401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2153482407433392644401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278802674094020387968327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH5)) = N3.frac (13278802674094020387968327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082TAtanH4 = N3.frac (13278802674094020387968327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd0fe9b5ea0c3591
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13278802674094020387968327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278802674094020387968327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH5)) = q11EdgeS005G015082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G015082TAtanDown ^ 2) 4 1 q11EdgeS005G015082TAtanH5 q11EdgeS005G015082TAtanH4
    q11EdgeS005G015082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_521af78af582d141 : q11EdgeS005G015082TAtanH3 = N3.frac (144488492420106302161341241948528054914520788544735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanH3_exact : hsum (-q11EdgeS005G015082TAtanDown ^ 2) 3 3 = q11EdgeS005G015082TAtanH3 := by
  have hBridge1 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (-2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082TAtanH4 = N3.frac (13278802674094020387968327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd0fe9b5ea0c3591
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-2153482407433392644401 : Int) * (13278802674094020387968327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28595667950440962974793784340566290202361887127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH4) = N3.frac (-28595667950440962974793784340566290202361887127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28595667950440962974793784340566290202361887127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144488492420106302161341241948528054914520788544735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH4)) = N3.frac (144488492420106302161341241948528054914520788544735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082TAtanH3 = N3.frac (144488492420106302161341241948528054914520788544735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_521af78af582d141
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (144488492420106302161341241948528054914520788544735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144488492420106302161341241948528054914520788544735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH4)) = q11EdgeS005G015082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G015082TAtanDown ^ 2) 3 2 q11EdgeS005G015082TAtanH4 q11EdgeS005G015082TAtanH3
    q11EdgeS005G015082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_3dc97e23c24bed47 : q11EdgeS005G015082TAtanH2 = N3.frac (1222869248758903980278276477241967957526419517881724962660581920245106611093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanH2_exact : hsum (-q11EdgeS005G015082TAtanDown ^ 2) 2 4 = q11EdgeS005G015082TAtanH2 := by
  have hBridge1 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (-2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082TAtanH3 = N3.frac (144488492420106302161341241948528054914520788544735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_521af78af582d141
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-2153482407433392644401 : Int) * (144488492420106302161341241948528054914520788544735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-311153426503272024589738154574914788405364530615795063538235450135778735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH3) = N3.frac (-311153426503272024589738154574914788405364530615795063538235450135778735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-311153426503272024589738154574914788405364530615795063538235450135778735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222869248758903980278276477241967957526419517881724962660581920245106611093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH3)) = N3.frac (1222869248758903980278276477241967957526419517881724962660581920245106611093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082TAtanH2 = N3.frac (1222869248758903980278276477241967957526419517881724962660581920245106611093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3dc97e23c24bed47
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1222869248758903980278276477241967957526419517881724962660581920245106611093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222869248758903980278276477241967957526419517881724962660581920245106611093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH3)) = q11EdgeS005G015082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G015082TAtanDown ^ 2) 2 3 q11EdgeS005G015082TAtanH3 q11EdgeS005G015082TAtanH2
    q11EdgeS005G015082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_08fa4d309181de2f : q11EdgeS005G015082TAtanH1 = N3.frac (2464431599074857556322642241584502931893206364464224548869254701669514826478791151503408447660804987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanH1_exact : hsum (-q11EdgeS005G015082TAtanDown ^ 2) 1 5 = q11EdgeS005G015082TAtanH1 := by
  have hBridge1 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (-2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082TAtanH2 = N3.frac (1222869248758903980278276477241967957526419517881724962660581920245106611093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3dc97e23c24bed47
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-2153482407433392644401 : Int) * (1222869248758903980278276477241967957526419517881724962660581920245106611093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2633427413793588843607829041329760472917358857709400419578355365148956797848683773112762750940293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH2) = N3.frac (-2633427413793588843607829041329760472917358857709400419578355365148956797848683773112762750940293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2633427413793588843607829041329760472917358857709400419578355365148956797848683773112762750940293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464431599074857556322642241584502931893206364464224548869254701669514826478791151503408447660804987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH2)) = N3.frac (2464431599074857556322642241584502931893206364464224548869254701669514826478791151503408447660804987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082TAtanH1 = N3.frac (2464431599074857556322642241584502931893206364464224548869254701669514826478791151503408447660804987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08fa4d309181de2f
  have hInt23 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2464431599074857556322642241584502931893206364464224548869254701669514826478791151503408447660804987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464431599074857556322642241584502931893206364464224548869254701669514826478791151503408447660804987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH2)) = q11EdgeS005G015082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G015082TAtanDown ^ 2) 1 4 q11EdgeS005G015082TAtanH2 q11EdgeS005G015082TAtanH1
    q11EdgeS005G015082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_31b3de1ab2c09085 : q11EdgeS005G015082TAtanH0 = N3.frac (8942188717478207613406519671765941806966526859030611000103725264997302369031744451508116967470613000068545608500573766120053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanH0_exact : hsum (-q11EdgeS005G015082TAtanDown ^ 2) 0 6 = q11EdgeS005G015082TAtanH0 := by
  have hBridge1 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (-2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082TAtanH1 = N3.frac (2464431599074857556322642241584502931893206364464224548869254701669514826478791151503408447660804987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08fa4d309181de2f
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-2153482407433392644401 : Int) * (2464431599074857556322642241584502931893206364464224548869254701669514826478791151503408447660804987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5307110092930649751240259224494337585903713122648471854509405416041641256610287883604181645064585856858882384996298427787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH1) = N3.frac (-5307110092930649751240259224494337585903713122648471854509405416041641256610287883604181645064585856858882384996298427787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5307110092930649751240259224494337585903713122648471854509405416041641256610287883604181645064585856858882384996298427787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942188717478207613406519671765941806966526859030611000103725264997302369031744451508116967470613000068545608500573766120053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH1)) = N3.frac (8942188717478207613406519671765941806966526859030611000103725264997302369031744451508116967470613000068545608500573766120053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082TAtanH0 = N3.frac (8942188717478207613406519671765941806966526859030611000103725264997302369031744451508116967470613000068545608500573766120053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_31b3de1ab2c09085
  have hInt23 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8942188717478207613406519671765941806966526859030611000103725264997302369031744451508116967470613000068545608500573766120053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942188717478207613406519671765941806966526859030611000103725264997302369031744451508116967470613000068545608500573766120053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G015082TAtanDown ^ 2)) * q11EdgeS005G015082TAtanH1)) = q11EdgeS005G015082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G015082TAtanDown ^ 2) 0 5 q11EdgeS005G015082TAtanH1 q11EdgeS005G015082TAtanH0
    q11EdgeS005G015082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G015082TAtanP0_exact : (q11EdgeS005G015082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G015082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_05a31735ffb79d98 : q11EdgeS005G015082TAtanP1 = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanP1_exact : (q11EdgeS005G015082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082TAtanP1 := by
  have hBridge1 : q11EdgeS005G015082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge9 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (2153482407433392644401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G015082TAtanP0 * (q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G015082TAtanP1 = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05a31735ffb79d98
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2153482407433392644401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2153482407433392644401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082TAtanP0 * (q11EdgeS005G015082TAtanDown ^ 2)) = q11EdgeS005G015082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082TAtanDown ^ 2) 0 q11EdgeS005G015082TAtanP0 q11EdgeS005G015082TAtanP1 q11EdgeS005G015082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_1761709b9000496d : q11EdgeS005G015082TAtanP2 = N3.frac (4637486479125120519269350290634891636648801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanP2_exact : (q11EdgeS005G015082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082TAtanP2 := by
  have hBridge1 : q11EdgeS005G015082TAtanP1 = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05a31735ffb79d98
  have hBridge2 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge9 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2153482407433392644401 : Int) * (2153482407433392644401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4637486479125120519269350290634891636648801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G015082TAtanP1 * (q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (4637486479125120519269350290634891636648801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G015082TAtanP2 = N3.frac (4637486479125120519269350290634891636648801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1761709b9000496d
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4637486479125120519269350290634891636648801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4637486479125120519269350290634891636648801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082TAtanP1 * (q11EdgeS005G015082TAtanDown ^ 2)) = q11EdgeS005G015082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082TAtanDown ^ 2) 1 q11EdgeS005G015082TAtanP1 q11EdgeS005G015082TAtanP2 q11EdgeS005G015082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_9894abe6d65d4d2d : q11EdgeS005G015082TAtanP3 = N3.frac (9986745547506172318563169211996545998722062982749309711116013201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanP3_exact : (q11EdgeS005G015082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082TAtanP3 := by
  have hBridge1 : q11EdgeS005G015082TAtanP2 = N3.frac (4637486479125120519269350290634891636648801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1761709b9000496d
  have hBridge2 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge9 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (4637486479125120519269350290634891636648801 : Int) * (2153482407433392644401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9986745547506172318563169211996545998722062982749309711116013201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G015082TAtanP2 * (q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (9986745547506172318563169211996545998722062982749309711116013201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G015082TAtanP3 = N3.frac (9986745547506172318563169211996545998722062982749309711116013201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9894abe6d65d4d2d
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9986745547506172318563169211996545998722062982749309711116013201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9986745547506172318563169211996545998722062982749309711116013201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082TAtanP2 * (q11EdgeS005G015082TAtanDown ^ 2)) = q11EdgeS005G015082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082TAtanDown ^ 2) 2 q11EdgeS005G015082TAtanP2 q11EdgeS005G015082TAtanP3 q11EdgeS005G015082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_761203795e3267a0 : q11EdgeS005G015082TAtanP4 = N3.frac (21506280844068306873729797008210292438564617559360973396998383745291173153077814737601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanP4_exact : (q11EdgeS005G015082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082TAtanP4 := by
  have hBridge1 : q11EdgeS005G015082TAtanP3 = N3.frac (9986745547506172318563169211996545998722062982749309711116013201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9894abe6d65d4d2d
  have hBridge2 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge9 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (9986745547506172318563169211996545998722062982749309711116013201 : Int) * (2153482407433392644401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21506280844068306873729797008210292438564617559360973396998383745291173153077814737601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G015082TAtanP3 * (q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (21506280844068306873729797008210292438564617559360973396998383745291173153077814737601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G015082TAtanP4 = N3.frac (21506280844068306873729797008210292438564617559360973396998383745291173153077814737601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_761203795e3267a0
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21506280844068306873729797008210292438564617559360973396998383745291173153077814737601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21506280844068306873729797008210292438564617559360973396998383745291173153077814737601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082TAtanP3 * (q11EdgeS005G015082TAtanDown ^ 2)) = q11EdgeS005G015082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082TAtanDown ^ 2) 3 q11EdgeS005G015082TAtanP3 q11EdgeS005G015082TAtanP4 q11EdgeS005G015082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_cabf6516bef45238 : q11EdgeS005G015082TAtanP5 = N3.frac (46313397447022873085095622179942621246111229195022188809595736855161852004838507903965046186862267316822001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanP5_exact : (q11EdgeS005G015082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082TAtanP5 := by
  have hBridge1 : q11EdgeS005G015082TAtanP4 = N3.frac (21506280844068306873729797008210292438564617559360973396998383745291173153077814737601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_761203795e3267a0
  have hBridge2 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge9 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (21506280844068306873729797008210292438564617559360973396998383745291173153077814737601 : Int) * (2153482407433392644401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (46313397447022873085095622179942621246111229195022188809595736855161852004838507903965046186862267316822001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G015082TAtanP4 * (q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (46313397447022873085095622179942621246111229195022188809595736855161852004838507903965046186862267316822001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G015082TAtanP5 = N3.frac (46313397447022873085095622179942621246111229195022188809595736855161852004838507903965046186862267316822001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cabf6516bef45238
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46313397447022873085095622179942621246111229195022188809595736855161852004838507903965046186862267316822001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (46313397447022873085095622179942621246111229195022188809595736855161852004838507903965046186862267316822001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082TAtanP4 * (q11EdgeS005G015082TAtanDown ^ 2)) = q11EdgeS005G015082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082TAtanDown ^ 2) 4 q11EdgeS005G015082TAtanP4 q11EdgeS005G015082TAtanP5 q11EdgeS005G015082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_e726fc1eaee206f6 : q11EdgeS005G015082TAtanP6 = N3.frac (99735086630634357506107001548307623919478670120924767034707953053854362109392136214552736893804878318903613921240448884806266401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanP6_exact : (q11EdgeS005G015082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082TAtanP6 := by
  have hBridge1 : q11EdgeS005G015082TAtanP5 = N3.frac (46313397447022873085095622179942621246111229195022188809595736855161852004838507903965046186862267316822001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cabf6516bef45238
  have hBridge2 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405629049 : Int) * (-46405629049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482407433392644401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G015082TAtanDown ^ 2) = (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanDown) := pow_two q11EdgeS005G015082TAtanDown
  have hBridge9 : (q11EdgeS005G015082TAtanDown ^ 2) = N3.frac (2153482407433392644401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (46313397447022873085095622179942621246111229195022188809595736855161852004838507903965046186862267316822001 : Int) * (2153482407433392644401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (99735086630634357506107001548307623919478670120924767034707953053854362109392136214552736893804878318903613921240448884806266401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G015082TAtanP5 * (q11EdgeS005G015082TAtanDown ^ 2)) = N3.frac (99735086630634357506107001548307623919478670120924767034707953053854362109392136214552736893804878318903613921240448884806266401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G015082TAtanP6 = N3.frac (99735086630634357506107001548307623919478670120924767034707953053854362109392136214552736893804878318903613921240448884806266401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e726fc1eaee206f6
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99735086630634357506107001548307623919478670120924767034707953053854362109392136214552736893804878318903613921240448884806266401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (99735086630634357506107001548307623919478670120924767034707953053854362109392136214552736893804878318903613921240448884806266401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082TAtanP5 * (q11EdgeS005G015082TAtanDown ^ 2)) = q11EdgeS005G015082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082TAtanDown ^ 2) 5 q11EdgeS005G015082TAtanP5 q11EdgeS005G015082TAtanP6 q11EdgeS005G015082TAtanP5_exact hBridge19
def q11EdgeS005G015082TAtanSeries : QI := ⟨((-501665399565738270451984302408108586209852743285633719643649450083278824209957184710215248015751150088050780715995419896976433320119396795513421095067600852517 : Rat) / (3465 * 2 ^ 520)), ((-501665399554921409257915760624594112677761549493879789543371370051754941258982289031497323473381955586475877241362971279593593536313265707771014671876343949787 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G015082TAtanShifted : QI := ⟨((682035622593657888369264244595801206520809989421351836556271822380596341612882527174206883556331662346035512319057110304633516152577908118862491562517207791345850945530385643 : Rat) / (330448150634765625 * 2 ^ 520)), ((682035622594689464640889935411697312750906552467441241983174343198259740314812649895092816298222153222412354632068128927402014157805175543855216960332985187370105220281510677 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G015082TAtanPositive : QI := ⟨((1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643 : Rat) / (330448150634765625 * 2 ^ 520)), ((1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G015082TAtanValue : QI := ⟨((532974989313 : Rat) / 549755813888), ((266487494657 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_063cb6b8ac9b7ed5 : q11EdgeS005G015082TAtanSeries.lo = N3.frac (-501665399565738270451984302408108586209852743285633719643649450083278824209957184710215248015751150088050780715995419896976433320119396795513421095067600852517) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_3cea0c2cdab6da83 : q11EdgeS005G015082TAtanSeries.hi = N3.frac (-501665399554921409257915760624594112677761549493879789543371370051754941258982289031497323473381955586475877241362971279593593536313265707771014671876343949787) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G015082TAtanSeries_exact : atser q11EdgeS005G015082TAtanRatio = q11EdgeS005G015082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G015082TAtanRatio q11EdgeS005G015082TAtanDown q11EdgeS005G015082TAtanUp q11EdgeS005G015082TAtanH0 q11EdgeS005G015082TAtanP6 q11EdgeS005G015082TAtanSeries
    q11EdgeS005G015082TAtanDown_exact q11EdgeS005G015082TAtanUp_exact q11EdgeS005G015082TAtanH0_exact q11EdgeS005G015082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G015082TAtanSeries.lo = N3.frac (-501665399565738270451984302408108586209852743285633719643649450083278824209957184710215248015751150088050780715995419896976433320119396795513421095067600852517) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_063cb6b8ac9b7ed5
      have hBridge3 : q11EdgeS005G015082TAtanSeries.hi = N3.frac (-501665399554921409257915760624594112677761549493879789543371370051754941258982289031497323473381955586475877241362971279593593536313265707771014671876343949787) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cea0c2cdab6da83
      have hBridge4 : q11EdgeS005G015082TAtanDown = N3.frac (-46405629049) (1099511627776) := by simp only [q11EdgeS005G015082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G015082TAtanUp = N3.frac (-5800703631) (137438953472) := by simp only [q11EdgeS005G015082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G015082TAtanH0 = N3.frac (8942188717478207613406519671765941806966526859030611000103725264997302369031744451508116967470613000068545608500573766120053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_31b3de1ab2c09085
      have hBridge7 : q11EdgeS005G015082TAtanP6 = N3.frac (99735086630634357506107001548307623919478670120924767034707953053854362109392136214552736893804878318903613921240448884806266401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e726fc1eaee206f6
      have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-46405629049 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
      have hBridge11 : q11EdgeS005G015082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G015082TAtanDown) = N3.frac (46405629049) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-46405629049) (1099511627776))
      have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt16 : (-46405629049 : Int) * (8942188717478207613406519671765941806966526859030611000103725264997302369031744451508116967470613000068545608500573766120053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-414967892509446765249150551126091534246209409380069649806632375170474037722976038322049644604944066689817939081015607294228063518219597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanH0) = N3.frac (-414967892509446765249150551126091534246209409380069649806632375170474037722976038322049644604944066689817939081015607294228063518219597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (46405629049 : Int) * (99735086630634357506107001548307623919478670120924767034707953053854362109392136214552736893804878318903613921240448884806266401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4628269433351097273982850265952432249345926611099474711849400977467272247718972632050213383741605689453623832014596572882565330835478282649 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G015082TAtanDown) * q11EdgeS005G015082TAtanP6) = N3.frac (4628269433351097273982850265952432249345926611099474711849400977467272247718972632050213383741605689453623832014596572882565330835478282649) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (4628269433351097273982850265952432249345926611099474711849400977467272247718972632050213383741605689453623832014596572882565330835478282649 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (356020725642392097998680789688648634565071277776882670142261613651328634439920971696170260287815822265663371693430505606351179295036790973 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G015082TAtanDown) * q11EdgeS005G015082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (356020725642392097998680789688648634565071277776882670142261613651328634439920971696170260287815822265663371693430505606351179295036790973) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt34 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt35 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt36 : ((-414967892509446765249150551126091534246209409380069649806632375170474037722976038322049644604944066689817939081015607294228063518219597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (356020725642392097998680789688648634565071277776882670142261613651328634439920971696170260287815822265663371693430505606351179295036790973 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-501665399565738270451984302408108586209852743285633719643649450083278824209957184710215248015751150088050780715995419896976433320119396795513421095067600852517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanH0) - (((-q11EdgeS005G015082TAtanDown) * q11EdgeS005G015082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-501665399565738270451984302408108586209852743285633719643649450083278824209957184710215248015751150088050780715995419896976433320119396795513421095067600852517) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt39 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt40 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt41 : ((-414967892509446765249150551126091534246209409380069649806632375170474037722976038322049644604944066689817939081015607294228063518219597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (356020725642392097998680789688648634565071277776882670142261613651328634439920971696170260287815822265663371693430505606351179295036790973 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-501665399565738267984760673706331347078994870743298682107705495089481920124084202106507811347098816233590876921431771595929267484645992943499748580462639409627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanH0) + (((-q11EdgeS005G015082TAtanDown) * q11EdgeS005G015082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-501665399565738267984760673706331347078994870743298682107705495089481920124084202106507811347098816233590876921431771595929267484645992943499748580462639409627) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-5800703631 : Int) * 1099511627776 - (-46405629049 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
      have hBridge47 : (q11EdgeS005G015082TAtanUp - q11EdgeS005G015082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt51 : ((-501665399565738267984760673706331347078994870743298682107705495089481920124084202106507811347098816233590876921431771595929267484645992943499748580462639409627 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-501665399554921409257915760624594112677761549493879789543371370051754941258982289031497323473381955586475877241362971279593593536313265707771014671876343949787 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanH0) + (((-q11EdgeS005G015082TAtanDown) * q11EdgeS005G015082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G015082TAtanUp - q11EdgeS005G015082TAtanDown)) = N3.frac (-501665399554921409257915760624594112677761549493879789543371370051754941258982289031497323473381955586475877241362971279593593536313265707771014671876343949787) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt55 : (-501665399565738270451984302408108586209852743285633719643649450083278824209957184710215248015751150088050780715995419896976433320119396795513421095067600852517 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-501665399565738270451984302408108586209852743285633719643649450083278824209957184710215248015751150088050780715995419896976433320119396795513421095067600852517 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanH0) - (((-q11EdgeS005G015082TAtanDown) * q11EdgeS005G015082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G015082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt59 : (-501665399554921409257915760624594112677761549493879789543371370051754941258982289031497323473381955586475877241362971279593593536313265707771014671876343949787 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-501665399554921409257915760624594112677761549493879789543371370051754941258982289031497323473381955586475877241362971279593593536313265707771014671876343949787 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G015082TAtanDown * q11EdgeS005G015082TAtanH0) + (((-q11EdgeS005G015082TAtanDown) * q11EdgeS005G015082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G015082TAtanUp - q11EdgeS005G015082TAtanDown)) = q11EdgeS005G015082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_a662f661c10a1c6b : q11EdgeS005G015082TAtanShifted.lo = N3.frac (682035622593657888369264244595801206520809989421351836556271822380596341612882527174206883556331662346035512319057110304633516152577908118862491562517207791345850945530385643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_44a45d92632365f0 : q11EdgeS005G015082TAtanShifted.hi = N3.frac (682035622594689464640889935411697312750906552467441241983174343198259740314812649895092816298222153222412354632068128927402014157805175543855216960332985187370105220281510677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G015082TAtanShifted_exact : atanS q11EdgeS005G015082TAtanReduced = q11EdgeS005G015082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G015082TAtanReduced q11EdgeS005G015082TAtanRatio q11EdgeS005G015082TAtanIndex q11EdgeS005G015082TAtanSeries q11EdgeS005G015082TAtanShifted
    q11EdgeS005G015082TAtanIndex_exact q11EdgeS005G015082TAtanRatio_exact q11EdgeS005G015082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G015082TAtanShifted.lo = N3.frac (682035622593657888369264244595801206520809989421351836556271822380596341612882527174206883556331662346035512319057110304633516152577908118862491562517207791345850945530385643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a662f661c10a1c6b
      have hBridge3 : q11EdgeS005G015082TAtanShifted.hi = N3.frac (682035622594689464640889935411697312750906552467441241983174343198259740314812649895092816298222153222412354632068128927402014157805175543855216960332985187370105220281510677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44a45d92632365f0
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
      have hBridge22 : q11EdgeS005G015082TAtanSeries.lo = N3.frac (-501665399565738270451984302408108586209852743285633719643649450083278824209957184710215248015751150088050780715995419896976433320119396795513421095067600852517) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_063cb6b8ac9b7ed5
      have hBridge23 : q11EdgeS005G015082TAtanSeries.hi = N3.frac (-501665399554921409257915760624594112677761549493879789543371370051754941258982289031497323473381955586475877241362971279593593536313265707771014671876343949787) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cea0c2cdab6da83
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
      have hInt27 : ((321750554396642193401 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-501665399565738270451984302408108586209852743285633719643649450083278824209957184710215248015751150088050780715995419896976433320119396795513421095067600852517 : Int) * 500000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (682035622593657888369264244595801206520809989421351836556271822380596341612882527174206883556331662346035512319057110304633516152577908118862491562517207791345850945530385643 : Int) * 500000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G015082TAtanSeries.lo) = N3.frac (682035622593657888369264244595801206520809989421351836556271822380596341612882527174206883556331662346035512319057110304633516152577908118862491562517207791345850945530385643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
      have hInt32 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-501665399554921409257915760624594112677761549493879789543371370051754941258982289031497323473381955586475877241362971279593593536313265707771014671876343949787 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (682035622594689464640889935411697312750906552467441241983174343198259740314812649895092816298222153222412354632068128927402014157805175543855216960332985187370105220281510677 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G015082TAtanSeries.hi) = N3.frac (682035622594689464640889935411697312750906552467441241983174343198259740314812649895092816298222153222412354632068128927402014157805175543855216960332985187370105220281510677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
      have hInt35 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
      have hInt36 : (682035622593657888369264244595801206520809989421351836556271822380596341612882527174206883556331662346035512319057110304633516152577908118862491562517207791345850945530385643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (682035622593657888369264244595801206520809989421351836556271822380596341612882527174206883556331662346035512319057110304633516152577908118862491562517207791345850945530385643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G015082TAtanSeries.lo) = q11EdgeS005G015082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
      have hInt39 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
      have hInt40 : (682035622594689464640889935411697312750906552467441241983174343198259740314812649895092816298222153222412354632068128927402014157805175543855216960332985187370105220281510677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (682035622594689464640889935411697312750906552467441241983174343198259740314812649895092816298222153222412354632068128927402014157805175543855216960332985187370105220281510677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G015082TAtanSeries.hi) = q11EdgeS005G015082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G015082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_99ce2598aea784cc : q11EdgeS005G015082TAtanPositive.lo = N3.frac (1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_857f0580fab43b91 : q11EdgeS005G015082TAtanPositive.hi = N3.frac (1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082TAtanPositive_exact : atanP q11EdgeS005G015082TAtanMagnitude = q11EdgeS005G015082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082TAtanMagnitude q11EdgeS005G015082TAtanReduced q11EdgeS005G015082TAtanShifted q11EdgeS005G015082TAtanPositive q11EdgeS005G015082TAtanReduced_exact q11EdgeS005G015082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G015082TAtanMagnitude = N3.frac (7287811) (5000000) := by simp only [q11EdgeS005G015082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082TAtanShifted.lo = N3.frac (682035622593657888369264244595801206520809989421351836556271822380596341612882527174206883556331662346035512319057110304633516152577908118862491562517207791345850945530385643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a662f661c10a1c6b
  have hBridge3 : q11EdgeS005G015082TAtanShifted.hi = N3.frac (682035622594689464640889935411697312750906552467441241983174343198259740314812649895092816298222153222412354632068128927402014157805175543855216960332985187370105220281510677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44a45d92632365f0
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 5000000 < (7287811 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G015082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (682035622594689464640889935411697312750906552467441241983174343198259740314812649895092816298222153222412354632068128927402014157805175543855216960332985187370105220281510677 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082TAtanShifted.hi) = N3.frac (1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (682035622593657888369264244595801206520809989421351836556271822380596341612882527174206883556331662346035512319057110304633516152577908118862491562517207791345850945530385643 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082TAtanShifted.lo) = N3.frac (1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G015082TAtanPositive.lo = N3.frac (1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99ce2598aea784cc
  have hBridge46 : q11EdgeS005G015082TAtanPositive.hi = N3.frac (1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_857f0580fab43b91
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082TAtanShifted.hi) = q11EdgeS005G015082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082TAtanShifted.lo) = q11EdgeS005G015082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G015082TAtanValue_exact : atanI q11LiteralS005G015082T = q11EdgeS005G015082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G015082T q11EdgeS005G015082TAtanMagnitude q11EdgeS005G015082TAtanPositive q11EdgeS005G015082TAtanValue q11EdgeS005G015082TAtanMagnitude_exact q11EdgeS005G015082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G015082T = N3.frac (7287811) (5000000) := by simp only [q11LiteralS005G015082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082TAtanPositive.lo = N3.frac (1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99ce2598aea784cc
  have hBridge3 : q11EdgeS005G015082TAtanPositive.hi = N3.frac (1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_857f0580fab43b91
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 5000000 ≤ (7287811 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G015082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt10 : (1065949978626 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 412982012631495722933917860622729412476682271156584330276175716892341856971350549480511509923981930732667849240640614238871738570657298924323474634259407149462973017613139968 rfl
  have hInt11 : (1099608452671502606895492266731794876243665202450399262469731989622710810007087477228646102755615335353485862752382109104154079339097293333614303961098933592897965528345105643 : Int) * 1099511627776 < ((1065949978626 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 721247833004517435025652369328033693766384197797337619279784742152968503482869183786541577066943859720114386809558950365822040822491989768654860175459376850537026982386860031 rfl
  have hBridge12 : (rdn q11EdgeS005G015082TAtanPositive.lo) = N3.frac (1065949978626) 1099511627776 := root129_rdn_cert (1065949978626 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : ((1065949978628 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 412982278821237514977639114401059514355157730757661432593481710940353386005871724880209098216025207989496330944272369114279683092486154095262798871000833598277913541473206271 rfl
  have hInt15 : (1099608452672534183172789106775871048263559616646242483427849842785143818456797402244758587299776924896197970500347756679186488524575558581630498255880457432387111477144824597 : Int) * 1099511627776 ≤ (1065949978628 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 721247566814775642981931115549703591887908738196260516962478748104956974448348008386843988774900582463285905105927195490414096300663134597715535938717950401722086458526793728 rfl
  have hBridge16 : (rup q11EdgeS005G015082TAtanPositive.hi) = N3.frac (1065949978628) 1099511627776 := root129_rup_cert (1065949978628 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G015082TAtanValue.lo = N3.frac (532974989313) (549755813888) := by simp only [q11EdgeS005G015082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G015082TAtanValue.hi = N3.frac (266487494657) (274877906944) := by simp only [q11EdgeS005G015082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1065949978626 : Int) * 549755813888 = (532974989313 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G015082TAtanPositive.lo) = q11EdgeS005G015082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1065949978628 : Int) * 274877906944 = (266487494657 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G015082TAtanPositive.hi) = q11EdgeS005G015082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G015082T : QI := ⟨((532974989313 : Rat) / 274877906944), ((266487494657 : Rat) / 137438953472)⟩
theorem q11EdgeS005G015082T_exact : smul 2 (atanI q11LiteralS005G015082T) = q11EdgeS005G015082T := by
  exact q11TFromAtan082_exact q11LiteralS005G015082T q11EdgeS005G015082TAtanValue q11EdgeS005G015082T q11EdgeS005G015082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G015082TAtanValue.lo = N3.frac (532974989313) (549755813888) := by simp only [q11EdgeS005G015082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G015082TAtanValue.hi = N3.frac (266487494657) (274877906944) := by simp only [q11EdgeS005G015082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G015082T.lo = N3.frac (532974989313) (274877906944) := by simp only [q11EdgeS005G015082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G015082T.hi = N3.frac (266487494657) (137438953472) := by simp only [q11EdgeS005G015082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (532974989313 : Int) * (274877906944 : Int) = (532974989313 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G015082TAtanValue.lo) = N3.frac (532974989313) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (532974989313 : Int) * 274877906944 = (532974989313 : Int) * 274877906944 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G015082TAtanValue.lo) = q11EdgeS005G015082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (266487494657 : Int) * (137438953472 : Int) = (266487494657 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G015082TAtanValue.hi) = N3.frac (266487494657) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (266487494657 : Int) * 137438953472 = (266487494657 : Int) * 137438953472 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G015082TAtanValue.hi) = q11EdgeS005G015082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
