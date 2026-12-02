/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.Edges08_08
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

def q11EdgeS005G013082PE : List EV := [q11EdgeS005G013082P00, q11EdgeS005G013082P01, q11EdgeS005G013082P02, q11EdgeS005G013082P03, q11EdgeS005G013082P04, q11EdgeS005G013082P05, q11EdgeS005G013082P06, q11EdgeS005G013082P07, q11EdgeS005G013082P08]
def q11EdgeS005G013082FE : List EV := [q11EdgeS005G013082F00, q11EdgeS005G013082F01, q11EdgeS005G013082F02, q11EdgeS005G013082F03, q11EdgeS005G013082F04]
theorem q11EdgeS005G013082PE_exact : q11PEdges q11EdgeS005G013082X q11EdgeS005G013082Y = q11EdgeS005G013082PE := by
  change [edge (q11EdgeS005G013082X - pinnedEdge 0) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X - pinnedEdge 1) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X - pinnedEdge 2) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X - pinnedEdge 3) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X - pinnedEdge 4) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X - pinnedEdge 5) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X - pinnedEdge 6) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X - pinnedEdge 7) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X - pinnedEdge 8) q11EdgeS005G013082Y] = q11EdgeS005G013082PE
  rw [q11EdgeS005G013082P00_exact, q11EdgeS005G013082P01_exact, q11EdgeS005G013082P02_exact, q11EdgeS005G013082P03_exact, q11EdgeS005G013082P04_exact, q11EdgeS005G013082P05_exact, q11EdgeS005G013082P06_exact, q11EdgeS005G013082P07_exact, q11EdgeS005G013082P08_exact]
  rfl
theorem q11EdgeS005G013082FE_exact : q11FEdges q11EdgeS005G013082X q11EdgeS005G013082Y = q11EdgeS005G013082FE := by
  change [edge (q11EdgeS005G013082X + frequencyEdge 0) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X + frequencyEdge 1) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X + frequencyEdge 2) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X + frequencyEdge 3) q11EdgeS005G013082Y, edge (q11EdgeS005G013082X + frequencyEdge 4) q11EdgeS005G013082Y] = q11EdgeS005G013082FE
  rw [q11EdgeS005G013082F00_exact, q11EdgeS005G013082F01_exact, q11EdgeS005G013082F02_exact, q11EdgeS005G013082F03_exact, q11EdgeS005G013082F04_exact]
  rfl
def q11EdgeS005G013082W : QI := ⟨((-2033869738056260809783659002005118454299381482973 : Rat) / 523158379795107356344320000000000000000000000000), ((-333554636753641078256429517272659020281832240067643 : Rat) / 85797974286397606440468480000000000000000000000000)⟩
def q11EdgeS005G013082D : QI := ⟨((358892441549507055775665117534560879825454777 : Rat) / 117142834225694865326719631360000000000000000), ((358892442215039160159431787745533699200296633 : Rat) / 117142834225694865326719631360000000000000000)⟩
theorem q11EdgeS005G013082WCore_exact : q11WIcore q11EdgeS005G013082X q11EdgeS005G013082PE q11EdgeS005G013082FE q11EdgeS005G013082E0 q11EdgeS005G013082E2 q11LiteralS005G013082FS48 = q11EdgeS005G013082W := by
  exact q11WICore082_exact q11EdgeS005G013082X q11EdgeS005G013082PE q11EdgeS005G013082FE q11EdgeS005G013082E0 q11EdgeS005G013082E2 q11LiteralS005G013082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G013082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G013082X = (Li2Lean.P0.Q11Data.N3.frac (167729522561488249681) (213081574157867845000)) := by unfold q11EdgeS005G013082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G013082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20002745725) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (80010982915) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G013082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (54764022465) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (54764022675) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G013082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17297977907) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (8648988955) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G013082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18201412781) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1137588299) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G013082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1008168927) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (4032675711) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G013082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1201964965) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-9615719717) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G013082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12243899675) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-12243899673) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G013082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-21118966523) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-42237933035) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G013082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-32161634665) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-64323269253) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G013082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (377899673869) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (377899674051) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G013082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1189340255389) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (297335063849) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G013082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (598176141279) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (2392704565193) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G013082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1949572200405) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (974786100205) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G013082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1411915995765) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (5647663983071) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G013082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (74779160691) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (74779160693) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G013082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-336120262337) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-84030065145) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G013082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-215351479999) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-215351479919) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G013082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((20002745725 : Int) * (1099511627776) - (-64323269253) * (274877906944)) * (1099511627776) = (144334252153) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (20002745725) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-64323269253) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (144334252153) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((80010982915 : Int) * (549755813888) - (-32161634665) * (1099511627776)) * (1099511627776) = (144334252245) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (80010982915) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-32161634665) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (144334252245) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (144334252153) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (144334252245) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((74779160691 : Int) * (274877906944) - (-84030065145) * (549755813888)) * (549755813888) = (242839290981) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (74779160691) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-84030065145) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (242839290981) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((74779160693 : Int) * (1099511627776) - (-336120262337) * (549755813888)) * (1099511627776) = (485678583723) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (74779160693) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-336120262337) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (485678583723) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082E0.g q11EdgeS005G013082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (242839290981) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (485678583723) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((144334252153 : Int) * (549755813888) + (242839290981) * (1099511627776)) * (1099511627776) = (630012834115) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (144334252153) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (242839290981) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (630012834115) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((144334252245 : Int) * (1099511627776) + (485678583723) * (1099511627776)) * (8589934592) = (4921975281) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (144334252245) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (485678583723) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4921975281) (8589934592)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082E0.g q11EdgeS005G013082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (630012834115) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4921975281) (8589934592))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (111716112352080216719360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((167729522561488249681 : Int) * (1257187716482548928405104471)) * (111716112352080216719360000000000000000000000000) = (210867495455785583551240067072517154327737423751) * (213081574157867845000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (167729522561488249681) (213081574157867845000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (210867495455785583551240067072517154327737423751) (111716112352080216719360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (340597903512439685120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((167729522561488249681 : Int) * (157148464642155793327314923)) * (340597903512439685120000000000000000000000000) = (642888705992675819909802292198166859579055843) * (213081574157867845000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (167729522561488249681) (213081574157867845000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (642888705992675819909802292198166859579055843) (340597903512439685120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (213081574157867845000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (213081574157867845000) ≤ (167729522561488249681) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (167729522561488249681) (213081574157867845000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G013082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (210867495455785583551240067072517154327737423751) (111716112352080216719360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (642888705992675819909802292198166859579055843) (340597903512439685120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((377899673869 : Int) * (549755813888) - (74779160693) * (1099511627776)) * (1099511627776) = (228341352483) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (377899673869) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (74779160693) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (228341352483) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((377899674051 : Int) * (549755813888) - (74779160691) * (1099511627776)) * (1099511627776) = (228341352669) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (377899674051) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (74779160691) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (228341352669) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F00.g q11EdgeS005G013082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (228341352483) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (228341352669) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (111716112352080216719360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (111716112352080216719360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((210867495455785583551240067072517154327737423751 : Int) * (1099511627776) + (228341352483) * (111716112352080216719360000000000000000000000000)) * (111716112352080216719360000000000000000000000000) = (234068167048695494460357102525836703888284298751) * (111716112352080216719360000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (210867495455785583551240067072517154327737423751) (111716112352080216719360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (228341352483) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (234068167048695494460357102525836703888284298751) (111716112352080216719360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (340597903512439685120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (85149475878109921280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((642888705992675819909802292198166859579055843 : Int) * (1099511627776) + (228341352669) * (340597903512439685120000000000000000000000000)) * (85149475878109921280000000000000000000000000) = (178405615226681516253729428030606511342517867) * (340597903512439685120000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (642888705992675819909802292198166859579055843) (340597903512439685120000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (228341352669) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (178405615226681516253729428030606511342517867) (85149475878109921280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G013082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F00.g q11EdgeS005G013082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (234068167048695494460357102525836703888284298751) (111716112352080216719360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (178405615226681516253729428030606511342517867) (85149475878109921280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (111716112352080216719360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (111716112352080216719360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((234068167048695494460357102525836703888284298751 : Int) * (2000000000000000000000) + (1693147180559945309417) * (111716112352080216719360000000000000000000000000)) * (111716112352080216719360000000000000000000000000) = (328644077374716844045368666525499929815390858751) * (111716112352080216719360000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (234068167048695494460357102525836703888284298751) (111716112352080216719360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (328644077374716844045368666525499929815390858751) (111716112352080216719360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (85149475878109921280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (85149475878109921280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((178405615226681516253729428030606511342517867 : Int) * (1000000000000000000000) + (846573590279972654709) * (85149475878109921280000000000000000000000000)) * (85149475878109921280000000000000000000000000) = (250490912731270959535030816792679122650037867) * (85149475878109921280000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (178405615226681516253729428030606511342517867) (85149475878109921280000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (250490912731270959535030816792679122650037867) (85149475878109921280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G013082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F00.g q11EdgeS005G013082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (328644077374716844045368666525499929815390858751) (111716112352080216719360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (250490912731270959535030816792679122650037867) (85149475878109921280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0169 : ((20002745725 : Int) * (1099511627776) - (54764022675) * (274877906944)) * (1099511627776) = (25246960225) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (20002745725) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (54764022675) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (25246960225) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((80010982915 : Int) * (1099511627776) - (54764022465) * (1099511627776)) * (549755813888) = (12623480225) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (80010982915) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (54764022465) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12623480225) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25246960225) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (12623480225) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (25246960225)) * (4123168604160000000000) = (7069148863) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (25246960225) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7069148863) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (12623480225)) * (2061584302080000000000) = (3534574463) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12623480225) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (3534574463) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7069148863) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (3534574463) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((54764022465 : Int) * (274877906944) - (8648988955) * (1099511627776)) * (1099511627776) = (20168066645) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (54764022465) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (8648988955) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (20168066645) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((54764022675 : Int) * (549755813888) - (17297977907) * (1099511627776)) * (1099511627776) = (20168066861) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (54764022675) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (17297977907) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (20168066861) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20168066645) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (20168066861) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (20168066645)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20168066645) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (20168066861)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20168066861) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((17297977907 : Int) * (68719476736) - (1137588299) * (549755813888)) * (549755813888) = (8197271515) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (17297977907) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1137588299) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (8197271515) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((8648988955 : Int) * (1099511627776) - (18201412781) * (274877906944)) * (1099511627776) = (16394543039) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (8648988955) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (18201412781) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (16394543039) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8197271515) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (16394543039) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (8197271515)) * (1649267441664000000000) = (7062943334262056659) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (8197271515) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (7062943334262056659) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (16394543039)) * (16492674416640000000000) = (70629433381393522867) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (16394543039) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (70629433381393522867) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7062943334262056659) (1649267441664000000000)), (Li2Lean.P0.Q11Data.N3.frac (70629433381393522867) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((18201412781 : Int) * (1099511627776) - (4032675711) * (1099511627776)) * (549755813888) = (7084368535) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (18201412781) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4032675711) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7084368535) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((1137588299 : Int) * (274877906944) - (1008168927) * (68719476736)) * (274877906944) = (3542184269) * (68719476736) * (274877906944) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (1137588299) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (1008168927) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (3542184269) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7084368535) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (3542184269) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (7084368535)) * (41231686041600000000000) = (293206618663475929003) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (7084368535) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (293206618663475929003) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (3542184269)) * (103079215104000000000000) = (733016546969098524301) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (3542184269) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (733016546969098524301) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (293206618663475929003) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (733016546969098524301) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((1008168927 : Int) * (1099511627776) - (-9615719717) * (274877906944)) * (1099511627776) = (13648395425) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (1008168927) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-9615719717) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (13648395425) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((4032675711 : Int) * (137438953472) - (-1201964965) * (1099511627776)) * (1099511627776) = (13648395431) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (4032675711) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-1201964965) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (13648395431) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13648395425) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (13648395431) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (329853488332800000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (13648395425)) * (329853488332800000000) = (2848192926910089829) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (13648395425) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2848192926910089829) (329853488332800000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (13648395431)) * (8246337208320000000000) = (71204823204054748747) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (13648395431) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (71204823204054748747) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2848192926910089829) (329853488332800000000)), (Li2Lean.P0.Q11Data.N3.frac (71204823204054748747) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0426 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((-1201964965 : Int) * (549755813888) - (-12243899673) * (137438953472)) * (549755813888) = (7436039813) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (-1201964965) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-12243899673) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (7436039813) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((-9615719717 : Int) * (549755813888) - (-12243899675) * (1099511627776)) * (1099511627776) = (14872079633) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (-9615719717) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-12243899675) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (14872079633) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7436039813) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (14872079633) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (7436039813)) * (51539607552000000000000) = (597966922135028053703) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (7436039813) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (597966922135028053703) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (14872079633)) * (103079215104000000000000) = (1195933844832959018123) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (14872079633) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1195933844832959018123) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (597966922135028053703) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1195933844832959018123) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((-12243899675 : Int) * (1099511627776) - (-42237933035) * (549755813888)) * (1099511627776) = (17750133685) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-12243899675) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-42237933035) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17750133685) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-12243899673 : Int) * (549755813888) - (-21118966523) * (549755813888)) * (274877906944) = (4437533425) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-12243899673) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-21118966523) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (4437533425) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17750133685) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4437533425) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (17750133685)) * (20615843020800000000000) = (332815006590199973263) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (17750133685) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (332815006590199973263) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (4437533425)) * (1030792151040000000000) = (16640750343572498663) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4437533425) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (16640750343572498663) (1030792151040000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (332815006590199973263) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (16640750343572498663) (1030792151040000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-21118966523 : Int) * (1099511627776) - (-64323269253) * (549755813888)) * (1099511627776) = (22085336207) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-21118966523) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-64323269253) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (22085336207) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-42237933035 : Int) * (549755813888) - (-32161634665) * (1099511627776)) * (1099511627776) = (22085336295) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-42237933035) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-32161634665) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (22085336295) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P07.g q11EdgeS005G013082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22085336207) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (22085336295) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (22085336207)) * (103079215104000000000000) = (2070500269384164663793) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (22085336207) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2070500269384164663793) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (22085336295)) * (6871947673600000000000) = (138033351842277644247) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (22085336295) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (138033351842277644247) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P07.g q11EdgeS005G013082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2070500269384164663793) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (138033351842277644247) (6871947673600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0577 : ((1189340255389 : Int) * (1099511627776) - (377899674051) * (1099511627776)) * (549755813888) = (405720290669) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1189340255389) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (377899674051) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (405720290669) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((297335063849 : Int) * (1099511627776) - (377899673869) * (274877906944)) * (1099511627776) = (811440581527) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (297335063849) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (377899673869) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (811440581527) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (405720290669) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (811440581527) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (405720290669)) * (103079215104000000000000) = (59198299012988564579179) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (405720290669) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (59198299012988564579179) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (811440581527)) * (206158430208000000000000) = (118396598053553956767857) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (811440581527) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (118396598053553956767857) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (59198299012988564579179) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (118396598053553956767857) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0618 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((598176141279 : Int) * (274877906944) - (297335063849) * (274877906944)) * (137438953472) = (150420538715) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (598176141279) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (297335063849) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (150420538715) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((2392704565193 : Int) * (1099511627776) - (1189340255389) * (1099511627776)) * (274877906944) = (300841077451) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (2392704565193) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1189340255389) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (300841077451) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F02.g q11EdgeS005G013082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (150420538715) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (300841077451) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (150420538715)) * (8246337208320000000000) = (1961720513998080779683) * (300000000000) * (137438953472) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (150420538715) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1961720513998080779683) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (300841077451)) * (82463372083200000000000) = (19617205141350173016031) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (300841077451) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (19617205141350173016031) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F02.g q11EdgeS005G013082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1961720513998080779683) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (19617205141350173016031) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((1949572200405 : Int) * (1099511627776) - (2392704565193) * (549755813888)) * (1099511627776) = (1506439835617) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1949572200405) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2392704565193) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1506439835617) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((974786100205 : Int) * (274877906944) - (598176141279) * (274877906944)) * (137438953472) = (188304979463) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (974786100205) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (598176141279) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (188304979463) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F03.g q11EdgeS005G013082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1506439835617) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (188304979463) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1506439835617)) * (549755813888000000000000) = (3358123427174096004413) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1506439835617) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3358123427174096004413) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (188304979463)) * (68719476736000000000000) = (419765428421004317707) * (500000000000) * (137438953472) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (188304979463) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (419765428421004317707) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F03.g q11EdgeS005G013082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3358123427174096004413) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (419765428421004317707) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((1411915995765 : Int) * (274877906944) - (974786100205) * (274877906944)) * (34359738368) = (54641236945) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (1411915995765) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (974786100205) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (54641236945) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((5647663983071 : Int) * (549755813888) - (1949572200405) * (1099511627776)) * (1099511627776) = (1748519582261) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (5647663983071) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1949572200405) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1748519582261) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F04.g q11EdgeS005G013082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (54641236945) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (1748519582261) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (54641236945)) * (1) = (0) * (1) * (34359738368) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (54641236945) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1748519582261)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1748519582261) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F04.g q11EdgeS005G013082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (85149475878109921280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (340597903512439685120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((630012834115 : Int) * (85149475878109921280000000000000000000000000) - (250490912731270959535030816792679122650037867) * (1099511627776)) * (340597903512439685120000000000000000000000000) = (-806803322407652867625317641791630949828667093) * (1099511627776) * (85149475878109921280000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (630012834115) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (250490912731270959535030816792679122650037867) (85149475878109921280000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-806803322407652867625317641791630949828667093) (340597903512439685120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (111716112352080216719360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (111716112352080216719360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((4921975281 : Int) * (111716112352080216719360000000000000000000000000) - (328644077374716844045368666525499929815390858751) * (8589934592)) * (111716112352080216719360000000000000000000000000) = (-264631489432725027348912401571886648565390858751) * (8589934592) * (111716112352080216719360000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (4921975281) (8589934592)) - (Li2Lean.P0.Q11Data.N3.frac (328644077374716844045368666525499929815390858751) (111716112352080216719360000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-264631489432725027348912401571886648565390858751) (111716112352080216719360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082E0.g q11EdgeS005G013082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G013082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F00.g q11EdgeS005G013082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-806803322407652867625317641791630949828667093) (340597903512439685120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-264631489432725027348912401571886648565390858751) (111716112352080216719360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (4123168604160000000000) + (7069148863) * (1)) * (4123168604160000000000) = (7069148863) * (1) * (4123168604160000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (7069148863) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7069148863) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (2061584302080000000000) + (3534574463) * (1)) * (2061584302080000000000) = (3534574463) * (1) * (2061584302080000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (3534574463) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3534574463) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7069148863) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (3534574463) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((7069148863 : Int) * (1) + (0) * (4123168604160000000000)) * (4123168604160000000000) = (7069148863) * (4123168604160000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (7069148863) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (7069148863) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((3534574463 : Int) * (1) + (0) * (2061584302080000000000)) * (2061584302080000000000) = (3534574463) * (2061584302080000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (3534574463) (2061584302080000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (3534574463) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7069148863) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (3534574463) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((7069148863 : Int) * (1649267441664000000000) + (7062943334262056659) * (4123168604160000000000)) * (8246337208320000000000) = (35314716685448581021) * (4123168604160000000000) * (1649267441664000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (7069148863) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (7062943334262056659) (1649267441664000000000)) = (Li2Lean.P0.Q11Data.N3.frac (35314716685448581021) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((3534574463 : Int) * (16492674416640000000000) + (70629433381393522867) * (2061584302080000000000)) * (16492674416640000000000) = (70629433409670118571) * (2061584302080000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (3534574463) (2061584302080000000000)) + (Li2Lean.P0.Q11Data.N3.frac (70629433381393522867) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (70629433409670118571) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (35314716685448581021) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (70629433409670118571) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((35314716685448581021 : Int) * (41231686041600000000000) + (293206618663475929003) * (8246337208320000000000)) * (3435973836800000000000) = (39148350174226569509) * (8246337208320000000000) * (41231686041600000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (35314716685448581021) (8246337208320000000000)) + (Li2Lean.P0.Q11Data.N3.frac (293206618663475929003) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (39148350174226569509) (3435973836800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((70629433409670118571 : Int) * (103079215104000000000000) + (733016546969098524301) * (16492674416640000000000)) * (137438953472000000000000) = (1565934007706049020493) * (16492674416640000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (70629433409670118571) (16492674416640000000000)) + (Li2Lean.P0.Q11Data.N3.frac (733016546969098524301) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1565934007706049020493) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (39148350174226569509) (3435973836800000000000)), (Li2Lean.P0.Q11Data.N3.frac (1565934007706049020493) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (329853488332800000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((39148350174226569509 : Int) * (329853488332800000000) + (2848192926910089829) * (3435973836800000000000)) * (41231686041600000000000) = (825804317954480062733) * (3435973836800000000000) * (329853488332800000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (39148350174226569509) (3435973836800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2848192926910089829) (329853488332800000000)) = (Li2Lean.P0.Q11Data.N3.frac (825804317954480062733) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((1565934007706049020493 : Int) * (8246337208320000000000) + (71204823204054748747) * (137438953472000000000000)) * (412316860416000000000000) = (8258043183320884498829) * (137438953472000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (1565934007706049020493) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (71204823204054748747) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8258043183320884498829) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (825804317954480062733) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (8258043183320884498829) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((825804317954480062733 : Int) * (51539607552000000000000) + (597966922135028053703) * (41231686041600000000000)) * (68719476736000000000000) = (2173629759437504176159) * (41231686041600000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (825804317954480062733) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (597966922135028053703) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2173629759437504176159) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((8258043183320884498829 : Int) * (103079215104000000000000) + (1195933844832959018123) * (412316860416000000000000)) * (412316860416000000000000) = (13041778562652720571321) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (8258043183320884498829) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1195933844832959018123) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (13041778562652720571321) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2173629759437504176159) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (13041778562652720571321) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((2173629759437504176159 : Int) * (20615843020800000000000) + (332815006590199973263) * (68719476736000000000000)) * (206158430208000000000000) = (9849039344214512261107) * (68719476736000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (2173629759437504176159) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (332815006590199973263) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9849039344214512261107) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((13041778562652720571321 : Int) * (1030792151040000000000) + (16640750343572498663) * (412316860416000000000000)) * (137438953472000000000000) = (6566026233360573345507) * (412316860416000000000000) * (1030792151040000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (13041778562652720571321) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (16640750343572498663) (1030792151040000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6566026233360573345507) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9849039344214512261107) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (6566026233360573345507) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((9849039344214512261107 : Int) * (103079215104000000000000) + (2070500269384164663793) * (206158430208000000000000)) * (68719476736000000000000) = (4663346627660947196231) * (206158430208000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (9849039344214512261107) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2070500269384164663793) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4663346627660947196231) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((6566026233360573345507 : Int) * (6871947673600000000000) + (138033351842277644247) * (137438953472000000000000)) * (137438953472000000000000) = (9326693270206126230447) * (137438953472000000000000) * (6871947673600000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (6566026233360573345507) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (138033351842277644247) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9326693270206126230447) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P07.g q11EdgeS005G013082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4663346627660947196231) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9326693270206126230447) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (4663346627660947196231)) * (34359738368000000000000) = (4663346627660947196231) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (4663346627660947196231) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4663346627660947196231) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (9326693270206126230447)) * (68719476736000000000000) = (9326693270206126230447) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9326693270206126230447) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9326693270206126230447) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P07.g q11EdgeS005G013082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4663346627660947196231) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9326693270206126230447) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (340597903512439685120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (87193063299184559390720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-806803322407652867625317641791630949828667093 : Int) * (68719476736000000000000) - (9326693270206126230447) * (340597903512439685120000000000000000000000000)) * (87193063299184559390720000000000000000000000000) = (-218375602063745243398772539963486036856089947683) * (340597903512439685120000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-806803322407652867625317641791630949828667093) (340597903512439685120000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9326693270206126230447) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-218375602063745243398772539963486036856089947683) (87193063299184559390720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (111716112352080216719360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (1787457797633283467509760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-264631489432725027348912401571886648565390858751 : Int) * (34359738368000000000000) - (4663346627660947196231) * (111716112352080216719360000000000000000000000000)) * (1787457797633283467509760000000000000000000000000) = (-4476699836847862900839590483773667844867298661891) * (111716112352080216719360000000000000000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-264631489432725027348912401571886648565390858751) (111716112352080216719360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (4663346627660947196231) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4476699836847862900839590483773667844867298661891) (1787457797633283467509760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082E0.g q11EdgeS005G013082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G013082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F00.g q11EdgeS005G013082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P07.g q11EdgeS005G013082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-218375602063745243398772539963486036856089947683) (87193063299184559390720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4476699836847862900839590483773667844867298661891) (1787457797633283467509760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (59198299012988564579179) * (1)) * (103079215104000000000000) = (59198299012988564579179) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (59198299012988564579179) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (59198299012988564579179) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (118396598053553956767857) * (1)) * (206158430208000000000000) = (118396598053553956767857) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (118396598053553956767857) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (118396598053553956767857) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (59198299012988564579179) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (118396598053553956767857) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((59198299012988564579179 : Int) * (8246337208320000000000) + (1961720513998080779683) * (103079215104000000000000)) * (68719476736000000000000) = (55813203625309716216811) * (103079215104000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (59198299012988564579179) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1961720513998080779683) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (55813203625309716216811) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((118396598053553956767857 : Int) * (82463372083200000000000) + (19617205141350173016031) * (206158430208000000000000)) * (137438953472000000000000) = (111626407271286259538623) * (206158430208000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (118396598053553956767857) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (19617205141350173016031) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (111626407271286259538623) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F02.g q11EdgeS005G013082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (55813203625309716216811) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (111626407271286259538623) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((55813203625309716216811 : Int) * (549755813888000000000000) + (3358123427174096004413) * (68719476736000000000000)) * (549755813888000000000000) = (449863752429651825738901) * (68719476736000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (55813203625309716216811) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3358123427174096004413) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (449863752429651825738901) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((111626407271286259538623 : Int) * (68719476736000000000000) + (419765428421004317707) * (137438953472000000000000)) * (137438953472000000000000) = (112465938128128268174037) * (137438953472000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (111626407271286259538623) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (419765428421004317707) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (112465938128128268174037) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F02.g q11EdgeS005G013082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F03.g q11EdgeS005G013082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (449863752429651825738901) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (112465938128128268174037) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((449863752429651825738901 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (449863752429651825738901) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (449863752429651825738901) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (449863752429651825738901) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((112465938128128268174037 : Int) * (1) + (0) * (137438953472000000000000)) * (137438953472000000000000) = (112465938128128268174037) * (137438953472000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (112465938128128268174037) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (112465938128128268174037) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F02.g q11EdgeS005G013082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F03.g q11EdgeS005G013082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F04.g q11EdgeS005G013082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (449863752429651825738901) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (112465938128128268174037) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (87193063299184559390720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (174386126598369118781440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-218375602063745243398772539963486036856089947683 : Int) * (137438953472000000000000) - (112465938128128268174037) * (87193063299184559390720000000000000000000000000)) * (174386126598369118781440000000000000000000000000) = (-579450917920143285152923637677873048728049035991) * (87193063299184559390720000000000000000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-218375602063745243398772539963486036856089947683) (87193063299184559390720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (112465938128128268174037) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-579450917920143285152923637677873048728049035991) (174386126598369118781440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (1787457797633283467509760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (28599324762132535480156160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-4476699836847862900839590483773667844867298661891 : Int) * (549755813888000000000000) - (449863752429651825738901) * (1787457797633283467509760000000000000000000000000)) * (28599324762132535480156160000000000000000000000000) = (-95029950447250268434942575167109601909074288355881) * (1787457797633283467509760000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-4476699836847862900839590483773667844867298661891) (1787457797633283467509760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (449863752429651825738901) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-95029950447250268434942575167109601909074288355881) (28599324762132535480156160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082E0.g q11EdgeS005G013082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G013082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F00.g q11EdgeS005G013082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P07.g q11EdgeS005G013082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F02.g q11EdgeS005G013082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F03.g q11EdgeS005G013082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F04.g q11EdgeS005G013082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-579450917920143285152923637677873048728049035991) (174386126598369118781440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-95029950447250268434942575167109601909074288355881) (28599324762132535480156160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-215351479919) * (51539607552000000000000)) * (51539607552000000000000) = (14556614191628583314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-215351479919) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14556614191628583314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-215351479999) * (103079215104000000000000)) * (103079215104000000000000) = (29113228390841719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-215351479999) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (29113228390841719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G013082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14556614191628583314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (29113228390841719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (14556614191628583314171)) * (25769803776000000000000) = (14556614191628583314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (14556614191628583314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14556614191628583314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (29113228390841719454039)) * (51539607552000000000000) = (29113228390841719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (29113228390841719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (29113228390841719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G013082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14556614191628583314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (29113228390841719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (174386126598369118781440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (523158379795107356344320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-579450917920143285152923637677873048728049035991 : Int) * (51539607552000000000000) - (29113228390841719454039) * (174386126598369118781440000000000000000000000000)) * (523158379795107356344320000000000000000000000000) = (-2033869738056260809783659002005118454299381482973) * (174386126598369118781440000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-579450917920143285152923637677873048728049035991) (174386126598369118781440000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (29113228390841719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2033869738056260809783659002005118454299381482973) (523158379795107356344320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (28599324762132535480156160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (85797974286397606440468480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-95029950447250268434942575167109601909074288355881 : Int) * (25769803776000000000000) - (14556614191628583314171) * (28599324762132535480156160000000000000000000000000)) * (85797974286397606440468480000000000000000000000000) = (-333554636753641078256429517272659020281832240067643) * (28599324762132535480156160000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-95029950447250268434942575167109601909074288355881) (28599324762132535480156160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (14556614191628583314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-333554636753641078256429517272659020281832240067643) (85797974286397606440468480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082E0.g q11EdgeS005G013082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G013082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F00.g q11EdgeS005G013082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P07.g q11EdgeS005G013082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F02.g q11EdgeS005G013082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F03.g q11EdgeS005G013082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F04.g q11EdgeS005G013082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G013082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2033869738056260809783659002005118454299381482973) (523158379795107356344320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-333554636753641078256429517272659020281832240067643) (85797974286397606440468480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G013082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2033869738056260809783659002005118454299381482973) (523158379795107356344320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-333554636753641078256429517272659020281832240067643) (85797974286397606440468480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G013082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082E0.g q11EdgeS005G013082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G013082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F00.g q11EdgeS005G013082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P07.g q11EdgeS005G013082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F02.g q11EdgeS005G013082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F03.g q11EdgeS005G013082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F04.g q11EdgeS005G013082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G013082FS48.v))) q11EdgeS005G013082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082E0.g q11EdgeS005G013082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G013082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F00.g q11EdgeS005G013082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P00.g q11EdgeS005G013082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P01.g q11EdgeS005G013082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P02.g q11EdgeS005G013082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P03.g q11EdgeS005G013082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P04.g q11EdgeS005G013082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P05.g q11EdgeS005G013082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P06.g q11EdgeS005G013082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082P07.g q11EdgeS005G013082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F01.g q11EdgeS005G013082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F02.g q11EdgeS005G013082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F03.g q11EdgeS005G013082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G013082F04.g q11EdgeS005G013082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G013082FS48.v))) = q11EdgeS005G013082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G013082DCore_exact : q11DIcore q11EdgeS005G013082Xp q11EdgeS005G013082Yp q11EdgeS005G013082PE q11EdgeS005G013082FE q11EdgeS005G013082E0 q11EdgeS005G013082E2 q11LiteralS005G013082FS48 = q11EdgeS005G013082D := by
  refine q11DICore082_exact q11EdgeS005G013082Xp q11EdgeS005G013082Yp q11EdgeS005G013082PE q11EdgeS005G013082FE q11EdgeS005G013082E0 q11EdgeS005G013082E2 q11LiteralS005G013082FS48 q11EdgeGlobals082L11 q11EdgeS005G013082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G013082Xp = N3.frac (-52503084446775000) (42616314831573569) := by simp only [q11EdgeS005G013082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G013082Yp = N3.frac (-2602886096430347301) (8523262966314713800) := by simp only [q11EdgeS005G013082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G013082FS48.c0 = N3.frac (1531997909075225832317732076377310218301243296121866136405901640994906422268944268498782240703532178659885361574853765698510496379214197433258108280606939892693858936341240591096105860050790354632406373314842032451397866302790907874804512984947670554004121212574086754923447166561931080844708978328807915462732011253546779881846637577886372318664198924565635432950285712610266168218165477072371783420851488911240139125393589599244287573616657370093006058148253478775751659270149746004611949191894561516573589621761060913446672324678329287801057818473853423748126921620750967677428731161716589861630694551781370949973458395238769532056593325470899831532912048194055800657487085329993925116624011835691266772671422120533480648869247424669825565732616338546745035572909745056126978628108807550180387841) (1658222579159609211667125639763160561008447067756492245670981344417961201231955282944740058132473400012844482982413106489893535877875005152453504489041985977251838048017427022352212749201503792548563322885810630403266133198554005896791436896434636111722080571701423817915354463322291611925370681738723930311601429800467425142711162530240301611308630112575191102416428277013838619755349957872427559362013740592271946130612799793663856446942152120637492600686339499081591547456776324717378284928409320114487996904186102481776074496953577611967037621652866172813852495018584432611411883283855319695242489286954909863659697021251796536580447321922451066587134051464372248836825491477875799709150488880352047649717058302617033702195638618064315938267523328724028963071724281360527722636108807550180387841) := by simp only [q11LiteralS005G013082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G013082FS48.c1 = N3.frac (-43476776515478539570434735230479536128362284913150161154513889940910336239216009159131391737659966809132635051576205244544893251607410165110599962371044354023243407860967095535523728219219462513622305192086956559284938939288918390749219268626420046175370338850899519558921446917670383383142647532504183343602754408365190710900445026997085224154032536358301248905090605292187415438900235065173775339806394400049246152243450121985808206687890408382962167555412685824793412745875863713464484276285633250585882249487571575663614441002642209466731683034884158859628863302634633985929778704653275128576378103989489379187911201773080971320854160437923750700338251938247782449364542305925018633403573852461864347373151364181576001780770185139108719191748783301281220061476932246025816340851193217202922336680239784744574529) (70667335494289830629839942532905844329611879329726516361930761315300738101580416983916138452514059930083364566191905979533771947719616932322642588224572668100326857282721524856492080289246865796236843753629500204456461540539329502006455790131544761619320993017940668786672977875721713498375374526914984434907108610151360221330928307858410950333232570339727995845608112105174515513739040404568416123999449474023936521049036150835340198293327786496197840342963936767295003803115186600786115827223735827541784245768095051074536749419853435176523595036098329215759003883581521937838746755867899346069846508203295679388778374799328887688050122917547893410856787767017560226973997217820551711842529210246025289512470408313910542889680580706065302078384466507936488893159987376807560268499534716675147531711489784744574529) := by simp only [q11LiteralS005G013082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G013082FS48.s0 = N3.frac (634574289286827725946584669092279991436900106087189862877291400161909636304405456729128529441714374272102299318221633056278581313403649924985343126116574063171888401029872955991332457031450397486220100819280448424050927721662294358856870887568597753627539494920078806348288171149052842738031795896494568771562828891427724283368743461473879349744132190290235042555046430067669310151293979113942910057945209414089179174467321238828005779914212352715956615177007483293949475272493303520473269565935928658926890720598900504758164859908686500044209600081385869253556185243944768202724579764531589558056266691580290062862178763551060433801402890531683155757926133288498845936122242057862038305148711368165499566129030930201584677137131608512903353765930461317703522786858185716946044530645824884000000000) (1658222579159609211667125639763160561008447067756492245670981344417961201231955282944740058132473400012844482982413106489893535877875005152453504489041985977251838048017427022352212749201503792548563322885810630403266133198554005896791436896434636111722080571701423817915354463322291611925370681738723930311601429800467425142711162530240301611308630112575191102416428277013838619755349957872427559362013740592271946130612799793663856446942152120637492600686339499081591547456776324717378284928409320114487996904186102481776074496953577611967037621652866172813852495018584432611411883283855319695242489286954909863659697021251796536580447321922451066587134051464372248836825491477875799709150488880352047649717058302617033702195638618064315938267523328724028963071724281360527722636108807550180387841) := by simp only [q11LiteralS005G013082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G013082FS48.s1 = N3.frac (55710342035259926050745798145890242733223326540820274280270050369746813397999243504827750716390356916735957742398114793011560301743959058036386843235024542396710357316748833415294212168551558667291347925102524764623838389607441930914948203565743917915536624094562602511555246576966970224634078139737085992830217740990561476522290763659481605194647680513507651059713915797661435169641599310298452348090349160917063152783655556893232635568572262816990025988680621630000183223910683244155016624127515983942893567857475209943671100858357257290736497348167058900206290788489514928818548621671098583061820245443831217324472085022124703026002107563179627670742770916725952053071562392407129596946143028561263051298028795670671979019375913739526972297014324969181451714156835981394184651701999317069184032560257108250000000) (70667335494289830629839942532905844329611879329726516361930761315300738101580416983916138452514059930083364566191905979533771947719616932322642588224572668100326857282721524856492080289246865796236843753629500204456461540539329502006455790131544761619320993017940668786672977875721713498375374526914984434907108610151360221330928307858410950333232570339727995845608112105174515513739040404568416123999449474023936521049036150835340198293327786496197840342963936767295003803115186600786115827223735827541784245768095051074536749419853435176523595036098329215759003883581521937838746755867899346069846508203295679388778374799328887688050122917547893410856787767017560226973997217820551711842529210246025289512470408313910542889680580706065302078384466507936488893159987376807560268499534716675147531711489784744574529) := by simp only [q11LiteralS005G013082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G013082FS48.v.lo = N3.frac (-215351479999) (1099511627776) := by simp only [q11LiteralS005G013082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G013082FS48.v.hi = N3.frac (-215351479919) (1099511627776) := by simp only [q11LiteralS005G013082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G013082FS48.d.lo = N3.frac (225562987231) (1099511627776) := by simp only [q11LiteralS005G013082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G013082FS48.d.hi = N3.frac (225562988075) (1099511627776) := by simp only [q11LiteralS005G013082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G013082P00.g.lo = N3.frac (20002745725) (274877906944) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G013082P00.g.hi = N3.frac (80010982915) (1099511627776) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G013082P00.l.lo = N3.frac (225213258673) (1099511627776) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G013082P00.l.hi = N3.frac (450426517387) (2199023255552) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G013082P00.a.lo = N3.frac (498086351307) (1099511627776) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G013082P00.a.hi = N3.frac (498086351309) (1099511627776) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G013082PE.getD 0 dflt).g.lo = q11EdgeS005G013082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G013082PE.getD 0 dflt).g.lo = N3.frac (20002745725) (274877906944) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G013082PE.getD 0 dflt).g.hi = q11EdgeS005G013082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G013082PE.getD 0 dflt).g.hi = N3.frac (80010982915) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G013082PE.getD 0 dflt).l.lo = q11EdgeS005G013082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G013082PE.getD 0 dflt).l.lo = N3.frac (225213258673) (1099511627776) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G013082PE.getD 0 dflt).l.hi = q11EdgeS005G013082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G013082PE.getD 0 dflt).l.hi = N3.frac (450426517387) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G013082PE.getD 0 dflt).a.lo = q11EdgeS005G013082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G013082PE.getD 0 dflt).a.lo = N3.frac (498086351307) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G013082PE.getD 0 dflt).a.hi = q11EdgeS005G013082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G013082PE.getD 0 dflt).a.hi = N3.frac (498086351309) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-52503084446775000 : Int) * 1 < (0 : Int) * 42616314831573569 := by decide +kernel
  have hBridge38 : q11EdgeS005G013082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-52503084446775000 : Int) * (450426517387 : Int) * (11714283422569486532671963136 : Int) = (-2956097684929553601697115625 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) = N3.frac (-2956097684929553601697115625) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-52503084446775000 : Int) * (225213258673 : Int) * (5857141711284743266335981568 : Int) = (-1478048842330237646953696875 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge48 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) = N3.frac (-1478048842330237646953696875) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (8523262966314713800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-2602886096430347301 : Int) * 1 < (0 : Int) * 8523262966314713800 := by decide +kernel
  have hBridge52 : q11EdgeS005G013082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-2602886096430347301 : Int) * (498086351309 : Int) * (9371426738055589226137570508800 : Int) = (-1296462038643917616614765967009 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi) = N3.frac (-1296462038643917616614765967009) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-2602886096430347301 : Int) * (498086351307 : Int) * (9371426738055589226137570508800 : Int) = (-1296462038638711844421905272407 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo) = N3.frac (-1296462038638711844421905272407) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-2956097684929553601697115625 : Int) * 9371426738055589226137570508800 + (-1296462038643917616614765967009 : Int) * 11714283422569486532671963136) * (9371426738055589226137570508800 : Int) = (-3661340186587560497972458467009 : Int) * 11714283422569486532671963136 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) = N3.frac (-3661340186587560497972458467009) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-1478048842330237646953696875 : Int) * 9371426738055589226137570508800 + (-1296462038638711844421905272407 : Int) * 5857141711284743266335981568) * (9371426738055589226137570508800 : Int) = (-3661340186367092079547820272407 : Int) * 5857141711284743266335981568 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) = N3.frac (-3661340186367092079547820272407) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G013082P01.g.lo = N3.frac (54764022465) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G013082P01.g.hi = N3.frac (54764022675) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G013082P01.l.lo = N3.frac (360205773843) (2199023255552) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G013082P01.l.hi = N3.frac (180102887423) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G013082P01.a.lo = N3.frac (393021523147) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G013082P01.a.hi = N3.frac (393021523149) (1099511627776) := by simp only [q11EdgeS005G013082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G013082PE.getD 1 dflt).g.lo = q11EdgeS005G013082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G013082PE.getD 1 dflt).g.lo = N3.frac (54764022465) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G013082PE.getD 1 dflt).g.hi = q11EdgeS005G013082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G013082PE.getD 1 dflt).g.hi = N3.frac (54764022675) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G013082PE.getD 1 dflt).l.lo = q11EdgeS005G013082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G013082PE.getD 1 dflt).l.lo = N3.frac (360205773843) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G013082PE.getD 1 dflt).l.hi = q11EdgeS005G013082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G013082PE.getD 1 dflt).l.hi = N3.frac (180102887423) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G013082PE.getD 1 dflt).a.lo = q11EdgeS005G013082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G013082PE.getD 1 dflt).a.lo = N3.frac (393021523147) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G013082PE.getD 1 dflt).a.hi = q11EdgeS005G013082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G013082PE.getD 1 dflt).a.hi = N3.frac (393021523149) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-52503084446775000 : Int) * (180102887423 : Int) * (5857141711284743266335981568 : Int) = (-1181994638434722507551353125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) = N3.frac (-1181994638434722507551353125) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-52503084446775000 : Int) * (360205773843 : Int) * (11714283422569486532671963136 : Int) = (-2363989270286870802588290625 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) = N3.frac (-2363989270286870802588290625) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-2602886096430347301 : Int) * (393021523149 : Int) * (9371426738055589226137570508800 : Int) = (-1022990258202409988026081170849 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi) = N3.frac (-1022990258202409988026081170849) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-2602886096430347301 : Int) * (393021523147 : Int) * (9371426738055589226137570508800 : Int) = (-1022990258197204215833220476247 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo) = N3.frac (-1022990258197204215833220476247) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-1181994638434722507551353125 : Int) * 9371426738055589226137570508800 + (-1022990258202409988026081170849 : Int) * 5857141711284743266335981568) * (9371426738055589226137570508800 : Int) = (-2914181679697966000108246170849 : Int) * 5857141711284743266335981568 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) = N3.frac (-2914181679697966000108246170849) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-2363989270286870802588290625 : Int) * 9371426738055589226137570508800 + (-1022990258197204215833220476247 : Int) * 11714283422569486532671963136) * (9371426738055589226137570508800 : Int) = (-2914181674426700857903852976247 : Int) * 11714283422569486532671963136 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) = N3.frac (-2914181674426700857903852976247) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G013082P02.g.lo = N3.frac (17297977907) (549755813888) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G013082P02.g.hi = N3.frac (8648988955) (274877906944) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G013082P02.l.lo = N3.frac (144331765263) (1099511627776) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G013082P02.l.hi = N3.frac (144331765271) (1099511627776) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G013082P02.a.lo = N3.frac (139954614627) (549755813888) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G013082P02.a.hi = N3.frac (34988653657) (137438953472) := by simp only [q11EdgeS005G013082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G013082PE.getD 2 dflt).g.lo = q11EdgeS005G013082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G013082PE.getD 2 dflt).g.lo = N3.frac (17297977907) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G013082PE.getD 2 dflt).g.hi = q11EdgeS005G013082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G013082PE.getD 2 dflt).g.hi = N3.frac (8648988955) (274877906944) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G013082PE.getD 2 dflt).l.lo = q11EdgeS005G013082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G013082PE.getD 2 dflt).l.lo = N3.frac (144331765263) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G013082PE.getD 2 dflt).l.hi = q11EdgeS005G013082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G013082PE.getD 2 dflt).l.hi = N3.frac (144331765271) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G013082PE.getD 2 dflt).a.lo = q11EdgeS005G013082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G013082PE.getD 2 dflt).a.lo = N3.frac (139954614627) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G013082PE.getD 2 dflt).a.hi = q11EdgeS005G013082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G013082PE.getD 2 dflt).a.hi = N3.frac (34988653657) (137438953472) := hBridge137.trans hBridge126
  have hInt139 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-52503084446775000 : Int) * (144331765271 : Int) * (5857141711284743266335981568 : Int) = (-947232857546927524118878125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) = N3.frac (-947232857546927524118878125) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-52503084446775000 : Int) * (144331765263 : Int) * (5857141711284743266335981568 : Int) = (-947232857494424439672103125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) = N3.frac (-947232857494424439672103125) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-2602886096430347301 : Int) * (34988653657 : Int) * (1171428342256948653267196313600 : Int) = (-91071480136622125738913729757 : Int) * 8523262966314713800 * 137438953472 := by decide +kernel
  have hBridge153 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi) = N3.frac (-91071480136622125738913729757) (1171428342256948653267196313600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-2602886096430347301 : Int) * (139954614627 : Int) * (4685713369027794613068785254400 : Int) = (-364285920543885616859224571727 : Int) * 8523262966314713800 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo) = N3.frac (-364285920543885616859224571727) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-947232857546927524118878125 : Int) * 1171428342256948653267196313600 + (-91071480136622125738913729757 : Int) * 5857141711284743266335981568) * (1171428342256948653267196313600 : Int) = (-280518051646007630562689354757 : Int) * 5857141711284743266335981568 * 1171428342256948653267196313600 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) = N3.frac (-280518051646007630562689354757) (1171428342256948653267196313600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-947232857494424439672103125 : Int) * 4685713369027794613068785254400 + (-364285920543885616859224571727 : Int) * 5857141711284743266335981568) * (4685713369027794613068785254400 : Int) = (-1122072206539425168596907071727 : Int) * 5857141711284743266335981568 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) = N3.frac (-1122072206539425168596907071727) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G013082P03.g.lo = N3.frac (18201412781) (1099511627776) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G013082P03.g.hi = N3.frac (1137588299) (68719476736) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G013082P03.l.lo = N3.frac (240112075577) (2199023255552) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G013082P03.l.hi = N3.frac (240112075581) (2199023255552) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G013082P03.a.lo = N3.frac (160423385769) (1099511627776) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G013082P03.a.hi = N3.frac (160423385771) (1099511627776) := by simp only [q11EdgeS005G013082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G013082PE.getD 3 dflt).g.lo = q11EdgeS005G013082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G013082PE.getD 3 dflt).g.lo = N3.frac (18201412781) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G013082PE.getD 3 dflt).g.hi = q11EdgeS005G013082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G013082PE.getD 3 dflt).g.hi = N3.frac (1137588299) (68719476736) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G013082PE.getD 3 dflt).l.lo = q11EdgeS005G013082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G013082PE.getD 3 dflt).l.lo = N3.frac (240112075577) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G013082PE.getD 3 dflt).l.hi = q11EdgeS005G013082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G013082PE.getD 3 dflt).l.hi = N3.frac (240112075581) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G013082PE.getD 3 dflt).a.lo = q11EdgeS005G013082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G013082PE.getD 3 dflt).a.lo = N3.frac (160423385769) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G013082PE.getD 3 dflt).a.hi = q11EdgeS005G013082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G013082PE.getD 3 dflt).a.hi = N3.frac (160423385771) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-52503084446775000 : Int) * (240112075581 : Int) * (11714283422569486532671963136 : Int) = (-1575828072614958046462659375 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) = N3.frac (-1575828072614958046462659375) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-52503084446775000 : Int) * (240112075577 : Int) * (11714283422569486532671963136 : Int) = (-1575828072588706504239271875 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) = N3.frac (-1575828072588706504239271875) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-2602886096430347301 : Int) * (160423385771 : Int) * (9371426738055589226137570508800 : Int) = (-417563800365617911099831654071 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi) = N3.frac (-417563800365617911099831654071) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-2602886096430347301 : Int) * (160423385769 : Int) * (9371426738055589226137570508800 : Int) = (-417563800360412138906970959469 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo) = N3.frac (-417563800360412138906970959469) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-1575828072614958046462659375 : Int) * 9371426738055589226137570508800 + (-417563800365617911099831654071 : Int) * 11714283422569486532671963136) * (9371426738055589226137570508800 : Int) = (-1678226258457584348269959154071 : Int) * 11714283422569486532671963136 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) = N3.frac (-1678226258457584348269959154071) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-1575828072588706504239271875 : Int) * 9371426738055589226137570508800 + (-417563800360412138906970959469 : Int) * 11714283422569486532671963136) * (9371426738055589226137570508800 : Int) = (-1678226258431377342298388459469 : Int) * 11714283422569486532671963136 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) = N3.frac (-1678226258431377342298388459469) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G013082P04.g.lo = N3.frac (1008168927) (274877906944) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G013082P04.g.hi = N3.frac (4032675711) (1099511627776) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G013082P04.l.lo = N3.frac (108934123445) (1099511627776) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G013082P04.l.hi = N3.frac (54467061723) (549755813888) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G013082P04.a.lo = N3.frac (37011993379) (1099511627776) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G013082P04.a.hi = N3.frac (37011993381) (1099511627776) := by simp only [q11EdgeS005G013082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G013082PE.getD 4 dflt).g.lo = q11EdgeS005G013082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G013082PE.getD 4 dflt).g.lo = N3.frac (1008168927) (274877906944) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G013082PE.getD 4 dflt).g.hi = q11EdgeS005G013082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G013082PE.getD 4 dflt).g.hi = N3.frac (4032675711) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G013082PE.getD 4 dflt).l.lo = q11EdgeS005G013082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G013082PE.getD 4 dflt).l.lo = N3.frac (108934123445) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G013082PE.getD 4 dflt).l.hi = q11EdgeS005G013082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G013082PE.getD 4 dflt).l.hi = N3.frac (54467061723) (549755813888) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G013082PE.getD 4 dflt).a.lo = q11EdgeS005G013082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G013082PE.getD 4 dflt).a.lo = N3.frac (37011993379) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G013082PE.getD 4 dflt).a.hi = q11EdgeS005G013082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G013082PE.getD 4 dflt).a.hi = N3.frac (37011993381) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-52503084446775000 : Int) * (54467061723 : Int) * (2928570855642371633167990784 : Int) = (-357461092651296904161665625 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge239 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) = N3.frac (-357461092651296904161665625) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-52503084446775000 : Int) * (108934123445 : Int) * (5857141711284743266335981568 : Int) = (-714922185296030922767484375 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) = N3.frac (-714922185296030922767484375) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-2602886096430347301 : Int) * (37011993381 : Int) * (9371426738055589226137570508800 : Int) = (-96338002972576942032143214681 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi) = N3.frac (-96338002972576942032143214681) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-2602886096430347301 : Int) * (37011993379 : Int) * (9371426738055589226137570508800 : Int) = (-96338002967371169839282520079 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo) = N3.frac (-96338002967371169839282520079) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-357461092651296904161665625 : Int) * 9371426738055589226137570508800 + (-96338002972576942032143214681 : Int) * 2928570855642371633167990784) * (9371426738055589226137570508800 : Int) = (-1240213499456727035349473214681 : Int) * 2928570855642371633167990784 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) = N3.frac (-1240213499456727035349473214681) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (228571383855014371369209036800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-714922185296030922767484375 : Int) * 9371426738055589226137570508800 + (-96338002967371169839282520079 : Int) * 5857141711284743266335981568) * (228571383855014371369209036800 : Int) = (-30249109742463918201640427319 : Int) * 5857141711284743266335981568 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) = N3.frac (-30249109742463918201640427319) (228571383855014371369209036800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G013082P05.g.lo = N3.frac (-1201964965) (137438953472) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G013082P05.g.hi = N3.frac (-9615719717) (1099511627776) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G013082P05.l.lo = N3.frac (223566563349) (2199023255552) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G013082P05.l.hi = N3.frac (223566563351) (2199023255552) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G013082P05.a.lo = N3.frac (-87335430695) (1099511627776) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G013082P05.a.hi = N3.frac (-87335430693) (1099511627776) := by simp only [q11EdgeS005G013082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G013082PE.getD 5 dflt).g.lo = q11EdgeS005G013082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G013082PE.getD 5 dflt).g.lo = N3.frac (-1201964965) (137438953472) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G013082PE.getD 5 dflt).g.hi = q11EdgeS005G013082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G013082PE.getD 5 dflt).g.hi = N3.frac (-9615719717) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G013082PE.getD 5 dflt).l.lo = q11EdgeS005G013082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G013082PE.getD 5 dflt).l.lo = N3.frac (223566563349) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G013082PE.getD 5 dflt).l.hi = q11EdgeS005G013082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G013082PE.getD 5 dflt).l.hi = N3.frac (223566563351) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G013082PE.getD 5 dflt).a.lo = q11EdgeS005G013082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G013082PE.getD 5 dflt).a.lo = N3.frac (-87335430695) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G013082PE.getD 5 dflt).a.hi = q11EdgeS005G013082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G013082PE.getD 5 dflt).a.hi = N3.frac (-87335430693) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-52503084446775000 : Int) * (223566563351 : Int) * (11714283422569486532671963136 : Int) = (-1467241769386603228142878125 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) = N3.frac (-1467241769386603228142878125) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-52503084446775000 : Int) * (223566563349 : Int) * (11714283422569486532671963136 : Int) = (-1467241769373477457031184375 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) = N3.frac (-1467241769373477457031184375) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-2602886096430347301 : Int) * (-87335430693 : Int) * (9371426738055589226137570508800 : Int) = (227324178276565911408405109593 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi) = N3.frac (227324178276565911408405109593) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-2602886096430347301 : Int) * (-87335430695 : Int) * (1874285347611117845227514101760 : Int) = (45464835656354336720253160839 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo) = N3.frac (45464835656354336720253160839) (1874285347611117845227514101760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-1467241769386603228142878125 : Int) * 9371426738055589226137570508800 + (227324178276565911408405109593 : Int) * 11714283422569486532671963136) * (9371426738055589226137570508800 : Int) = (-946469237232716671105897390407 : Int) * 11714283422569486532671963136 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) = N3.frac (-946469237232716671105897390407) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-1467241769373477457031184375 : Int) * 1874285347611117845227514101760 + (45464835656354336720253160839 : Int) * 11714283422569486532671963136) * (1874285347611117845227514101760 : Int) = (-189293847443402056404736339161 : Int) * 11714283422569486532671963136 * 1874285347611117845227514101760 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) = N3.frac (-189293847443402056404736339161) (1874285347611117845227514101760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G013082P06.g.lo = N3.frac (-12243899675) (549755813888) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G013082P06.g.hi = N3.frac (-12243899673) (549755813888) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G013082P06.l.lo = N3.frac (256781147769) (2199023255552) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G013082P06.l.hi = N3.frac (128390573887) (1099511627776) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G013082P06.a.lo = N3.frac (-104746357143) (549755813888) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G013082P06.a.hi = N3.frac (-52373178571) (274877906944) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G013082PE.getD 6 dflt).g.lo = q11EdgeS005G013082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G013082PE.getD 6 dflt).g.lo = N3.frac (-12243899675) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G013082PE.getD 6 dflt).g.hi = q11EdgeS005G013082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G013082PE.getD 6 dflt).g.hi = N3.frac (-12243899673) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G013082PE.getD 6 dflt).l.lo = q11EdgeS005G013082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G013082PE.getD 6 dflt).l.lo = N3.frac (256781147769) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G013082PE.getD 6 dflt).l.hi = q11EdgeS005G013082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G013082PE.getD 6 dflt).l.hi = N3.frac (128390573887) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G013082PE.getD 6 dflt).a.lo = q11EdgeS005G013082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G013082PE.getD 6 dflt).a.lo = N3.frac (-104746357143) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G013082PE.getD 6 dflt).a.hi = q11EdgeS005G013082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G013082PE.getD 6 dflt).a.hi = N3.frac (-52373178571) (274877906944) := hBridge329.trans hBridge318
  have hInt331 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-52503084446775000 : Int) * (128390573887 : Int) * (5857141711284743266335981568 : Int) = (-842612642869883269545553125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge335 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) = N3.frac (-842612642869883269545553125) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-52503084446775000 : Int) * (256781147769 : Int) * (11714283422569486532671963136 : Int) = (-1685225285706952111311871875 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) = N3.frac (-1685225285706952111311871875) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-2602886096430347301 : Int) * (-52373178571 : Int) * (2342856684513897306534392627200 : Int) = (136321418328319704858820886871 : Int) * 8523262966314713800 * 274877906944 := by decide +kernel
  have hBridge345 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi) = N3.frac (136321418328319704858820886871) (2342856684513897306534392627200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-2602886096430347301 : Int) * (-104746357143 : Int) * (4685713369027794613068785254400 : Int) = (272642836659242295814072121043 : Int) * 8523262966314713800 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo) = N3.frac (272642836659242295814072121043) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-842612642869883269545553125 : Int) * 2342856684513897306534392627200 + (136321418328319704858820886871 : Int) * 5857141711284743266335981568) * (2342856684513897306534392627200 : Int) = (-200723638819633602959400363129 : Int) * 5857141711284743266335981568 * 2342856684513897306534392627200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) = N3.frac (-200723638819633602959400363129) (2342856684513897306534392627200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-1685225285706952111311871875 : Int) * 4685713369027794613068785254400 + (272642836659242295814072121043 : Int) * 11714283422569486532671963136) * (4685713369027794613068785254400 : Int) = (-401447277623538548710676628957 : Int) * 11714283422569486532671963136 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) = N3.frac (-401447277623538548710676628957) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G013082P07.g.lo = N3.frac (-21118966523) (549755813888) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G013082P07.g.hi = N3.frac (-42237933035) (1099511627776) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G013082P07.l.lo = N3.frac (315126727071) (2199023255552) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G013082P07.l.hi = N3.frac (315126727117) (2199023255552) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G013082P07.a.lo = N3.frac (-326648851485) (1099511627776) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G013082P07.a.hi = N3.frac (-326648851483) (1099511627776) := by simp only [q11EdgeS005G013082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G013082PE.getD 7 dflt).g.lo = q11EdgeS005G013082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G013082PE.getD 7 dflt).g.lo = N3.frac (-21118966523) (549755813888) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G013082PE.getD 7 dflt).g.hi = q11EdgeS005G013082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G013082PE.getD 7 dflt).g.hi = N3.frac (-42237933035) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G013082PE.getD 7 dflt).l.lo = q11EdgeS005G013082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G013082PE.getD 7 dflt).l.lo = N3.frac (315126727071) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G013082PE.getD 7 dflt).l.hi = q11EdgeS005G013082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G013082PE.getD 7 dflt).l.hi = N3.frac (315126727117) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G013082PE.getD 7 dflt).a.lo = q11EdgeS005G013082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G013082PE.getD 7 dflt).a.lo = N3.frac (-326648851485) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G013082PE.getD 7 dflt).a.hi = q11EdgeS005G013082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G013082PE.getD 7 dflt).a.hi = N3.frac (-326648851483) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-52503084446775000 : Int) * (315126727117 : Int) * (11714283422569486532671963136 : Int) = (-2068140645657459041962209375 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) = N3.frac (-2068140645657459041962209375) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-52503084446775000 : Int) * (315126727071 : Int) * (11714283422569486532671963136 : Int) = (-2068140645355566306393253125 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) = N3.frac (-2068140645355566306393253125) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-2602886096430347301 : Int) * (-326648851483 : Int) * (9371426738055589226137570508800 : Int) = (850229753940042131978458897383 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi) = N3.frac (850229753940042131978458897383) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-2602886096430347301 : Int) * (-326648851485 : Int) * (1874285347611117845227514101760 : Int) = (170045950789049580834263918397 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo) = N3.frac (170045950789049580834263918397) (1874285347611117845227514101760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-2068140645657459041962209375 : Int) * 9371426738055589226137570508800 + (850229753940042131978458897383 : Int) * 11714283422569486532671963136) * (9371426738055589226137570508800 : Int) = (-804282762585925101591308602617 : Int) * 11714283422569486532671963136 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)) = N3.frac (-804282762585925101591308602617) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-2068140645355566306393253125 : Int) * 1874285347611117845227514101760 + (170045950789049580834263918397 : Int) * 11714283422569486532671963136) * (1874285347611117845227514101760 : Int) = (-160856552467841028188656581603 : Int) * 11714283422569486532671963136 * 1874285347611117845227514101760 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)) = N3.frac (-160856552467841028188656581603) (1874285347611117845227514101760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G013082P08.g.lo = N3.frac (-32161634665) (549755813888) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G013082P08.g.hi = N3.frac (-64323269253) (1099511627776) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G013082P08.l.lo = N3.frac (197395887307) (1099511627776) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G013082P08.l.hi = N3.frac (394791774933) (2199023255552) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G013082P08.a.lo = N3.frac (-436653592269) (1099511627776) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G013082P08.a.hi = N3.frac (-436653592267) (1099511627776) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G013082PE.getD 8 dflt).g.lo = q11EdgeS005G013082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G013082PE.getD 8 dflt).g.lo = N3.frac (-32161634665) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G013082PE.getD 8 dflt).g.hi = q11EdgeS005G013082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G013082PE.getD 8 dflt).g.hi = N3.frac (-64323269253) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G013082PE.getD 8 dflt).l.lo = q11EdgeS005G013082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G013082PE.getD 8 dflt).l.lo = N3.frac (197395887307) (1099511627776) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G013082PE.getD 8 dflt).l.hi = q11EdgeS005G013082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G013082PE.getD 8 dflt).l.hi = N3.frac (394791774933) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G013082PE.getD 8 dflt).a.lo = q11EdgeS005G013082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G013082PE.getD 8 dflt).a.lo = N3.frac (-436653592269) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G013082PE.getD 8 dflt).a.hi = q11EdgeS005G013082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G013082PE.getD 8 dflt).a.hi = N3.frac (-436653592267) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-52503084446775000 : Int) * (394791774933 : Int) * (11714283422569486532671963136 : Int) = (-2590973237274936077211384375 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) = N3.frac (-2590973237274936077211384375) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-52503084446775000 : Int) * (197395887307 : Int) * (5857141711284743266335981568 : Int) = (-1295486617590687792448115625 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge436 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) = N3.frac (-1295486617590687792448115625) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-2602886096430347301 : Int) * (-436653592267 : Int) * (9371426738055589226137570508800 : Int) = (1136559564268140114536057921367 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi) = N3.frac (1136559564268140114536057921367) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-2602886096430347301 : Int) * (-436653592269 : Int) * (9371426738055589226137570508800 : Int) = (1136559564273345886728918615969 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo) = N3.frac (1136559564273345886728918615969) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-2590973237274936077211384375 : Int) * 9371426738055589226137570508800 + (1136559564268140114536057921367 : Int) * 11714283422569486532671963136) * (9371426738055589226137570508800 : Int) = (-936219025551808747233049578633 : Int) * 11714283422569486532671963136 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi)) = N3.frac (-936219025551808747233049578633) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-1295486617590687792448115625 : Int) * 9371426738055589226137570508800 + (1136559564273345886728918615969 : Int) * 5857141711284743266335981568) * (9371426738055589226137570508800 : Int) = (-936219023871754581188066384031 : Int) * 5857141711284743266335981568 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo)) = N3.frac (-936219023871754581188066384031) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G013082F00.g.lo = N3.frac (377899673869) (1099511627776) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G013082F00.g.hi = N3.frac (377899674051) (1099511627776) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G013082F00.l.lo = N3.frac (1160969310313) (2199023255552) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G013082F00.l.hi = N3.frac (580484655295) (1099511627776) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G013082F00.a.lo = N3.frac (473923257331) (549755813888) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G013082F00.a.hi = N3.frac (118480814333) (137438953472) := by simp only [q11EdgeS005G013082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G013082FE.getD 0 dflt).g.lo = q11EdgeS005G013082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G013082FE.getD 0 dflt).g.lo = N3.frac (377899673869) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G013082FE.getD 0 dflt).g.hi = q11EdgeS005G013082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G013082FE.getD 0 dflt).g.hi = N3.frac (377899674051) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G013082FE.getD 0 dflt).l.lo = q11EdgeS005G013082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G013082FE.getD 0 dflt).l.lo = N3.frac (1160969310313) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G013082FE.getD 0 dflt).l.hi = q11EdgeS005G013082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G013082FE.getD 0 dflt).l.hi = N3.frac (580484655295) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G013082FE.getD 0 dflt).a.lo = q11EdgeS005G013082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G013082FE.getD 0 dflt).a.lo = N3.frac (473923257331) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G013082FE.getD 0 dflt).a.hi = q11EdgeS005G013082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G013082FE.getD 0 dflt).a.hi = N3.frac (118480814333) (137438953472) := hBridge473.trans hBridge462
  have hInt475 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-52503084446775000 : Int) * (580484655295 : Int) * (5857141711284743266335981568 : Int) = (-3809654359626307706177953125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) = N3.frac (-3809654359626307706177953125) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-52503084446775000 : Int) * (1160969310313 : Int) * (11714283422569486532671963136 : Int) = (-7619308717434696113386321875 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) = N3.frac (-7619308717434696113386321875) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-2602886096430347301 : Int) * (118480814333 : Int) * (1171428342256948653267196313600 : Int) = (-308392064321111112636488665233 : Int) * 8523262966314713800 * 137438953472 := by decide +kernel
  have hBridge489 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi) = N3.frac (-308392064321111112636488665233) (1171428342256948653267196313600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-2602886096430347301 : Int) * (473923257331 : Int) * (4685713369027794613068785254400 : Int) = (-1233568257281841564449524313631 : Int) * 8523262966314713800 * 549755813888 := by decide +kernel
  have hBridge494 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo) = N3.frac (-1233568257281841564449524313631) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-3809654359626307706177953125 : Int) * 1171428342256948653267196313600 + (-308392064321111112636488665233 : Int) * 5857141711284743266335981568) * (1171428342256948653267196313600 : Int) = (-1070322936246372653872079290233 : Int) * 5857141711284743266335981568 * 1171428342256948653267196313600 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)) = N3.frac (-1070322936246372653872079290233) (1171428342256948653267196313600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-7619308717434696113386321875 : Int) * 4685713369027794613068785254400 + (-1233568257281841564449524313631 : Int) * 11714283422569486532671963136) * (4685713369027794613068785254400 : Int) = (-4281291744255720009804053063631 : Int) * 11714283422569486532671963136 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)) = N3.frac (-4281291744255720009804053063631) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G013082F01.g.lo = N3.frac (1189340255389) (1099511627776) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G013082F01.g.hi = N3.frac (297335063849) (274877906944) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G013082F01.l.lo = N3.frac (2049385158755) (2199023255552) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G013082F01.l.hi = N3.frac (1024692579379) (1099511627776) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G013082F01.a.lo = N3.frac (77052241835) (68719476736) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G013082F01.a.hi = N3.frac (616417934681) (549755813888) := by simp only [q11EdgeS005G013082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G013082FE.getD 1 dflt).g.lo = q11EdgeS005G013082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G013082FE.getD 1 dflt).g.lo = N3.frac (1189340255389) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G013082FE.getD 1 dflt).g.hi = q11EdgeS005G013082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G013082FE.getD 1 dflt).g.hi = N3.frac (297335063849) (274877906944) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G013082FE.getD 1 dflt).l.lo = q11EdgeS005G013082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G013082FE.getD 1 dflt).l.lo = N3.frac (2049385158755) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G013082FE.getD 1 dflt).l.hi = q11EdgeS005G013082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G013082FE.getD 1 dflt).l.hi = N3.frac (1024692579379) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G013082FE.getD 1 dflt).a.lo = q11EdgeS005G013082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G013082FE.getD 1 dflt).a.lo = N3.frac (77052241835) (68719476736) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G013082FE.getD 1 dflt).a.hi = q11EdgeS005G013082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G013082FE.getD 1 dflt).a.hi = N3.frac (616417934681) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-52503084446775000 : Int) * (1024692579379 : Int) * (5857141711284743266335981568 : Int) = (-6724940128389916498506590625 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) = N3.frac (-6724940128389916498506590625) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-52503084446775000 : Int) * (2049385158755 : Int) * (11714283422569486532671963136 : Int) = (-13449880256760144340345640625 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) = N3.frac (-13449880256760144340345640625) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-2602886096430347301 : Int) * (616417934681 : Int) * (4685713369027794613068785254400 : Int) = (-1604465671771484889853962645981 : Int) * 8523262966314713800 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi) = N3.frac (-1604465671771484889853962645981) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (117142834225694865326719631360 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-2602886096430347301 : Int) * (77052241835 : Int) * (117142834225694865326719631360 : Int) = (-40111641794222050093938307467 : Int) * 8523262966314713800 * 68719476736 := by decide +kernel
  have hBridge542 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo) = N3.frac (-40111641794222050093938307467) (117142834225694865326719631360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-6724940128389916498506590625 : Int) * 4685713369027794613068785254400 + (-1604465671771484889853962645981 : Int) * 5857141711284743266335981568) * (4685713369027794613068785254400 : Int) = (-6984417774483418088659235145981 : Int) * 5857141711284743266335981568 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) = N3.frac (-6984417774483418088659235145981) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (117142834225694865326719631360 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (117142834225694865326719631360 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-13449880256760144340345640625 : Int) * 117142834225694865326719631360 + (-40111641794222050093938307467 : Int) * 11714283422569486532671963136) * (117142834225694865326719631360 : Int) = (-174610444361823493497394713717 : Int) * 11714283422569486532671963136 * 117142834225694865326719631360 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) = N3.frac (-174610444361823493497394713717) (117142834225694865326719631360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G013082F02.g.lo = N3.frac (598176141279) (274877906944) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G013082F02.g.hi = N3.frac (2392704565193) (1099511627776) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G013082F02.l.lo = N3.frac (683576680537) (549755813888) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G013082F02.l.hi = N3.frac (2734306722193) (2199023255552) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G013082F02.a.lo = N3.frac (1370992955357) (1099511627776) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G013082F02.a.hi = N3.frac (1370992955359) (1099511627776) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G013082FE.getD 2 dflt).g.lo = q11EdgeS005G013082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G013082FE.getD 2 dflt).g.lo = N3.frac (598176141279) (274877906944) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G013082FE.getD 2 dflt).g.hi = q11EdgeS005G013082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G013082FE.getD 2 dflt).g.hi = N3.frac (2392704565193) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G013082FE.getD 2 dflt).l.lo = q11EdgeS005G013082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G013082FE.getD 2 dflt).l.lo = N3.frac (683576680537) (549755813888) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G013082FE.getD 2 dflt).l.hi = q11EdgeS005G013082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G013082FE.getD 2 dflt).l.hi = N3.frac (2734306722193) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G013082FE.getD 2 dflt).a.lo = q11EdgeS005G013082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G013082FE.getD 2 dflt).a.lo = N3.frac (1370992955357) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G013082FE.getD 2 dflt).a.hi = q11EdgeS005G013082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G013082FE.getD 2 dflt).a.hi = N3.frac (1370992955359) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-52503084446775000 : Int) * (2734306722193 : Int) * (11714283422569486532671963136 : Int) = (-17944942092335453627472196875 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) = N3.frac (-17944942092335453627472196875) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-52503084446775000 : Int) * (683576680537 : Int) * (2928570855642371633167990784 : Int) = (-4486235523010030944364771875 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge580 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) = N3.frac (-4486235523010030944364771875) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-2602886096430347301 : Int) * (1370992955359 : Int) * (9371426738055589226137570508800 : Int) = (-3568538501807892906492759136059 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi) = N3.frac (-3568538501807892906492759136059) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-2602886096430347301 : Int) * (1370992955357 : Int) * (9371426738055589226137570508800 : Int) = (-3568538501802687134299898441457 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo) = N3.frac (-3568538501802687134299898441457) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-17944942092335453627472196875 : Int) * 9371426738055589226137570508800 + (-3568538501807892906492759136059 : Int) * 11714283422569486532671963136) * (9371426738055589226137570508800 : Int) = (-17924492175676255808470516636059 : Int) * 11714283422569486532671963136 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)) = N3.frac (-17924492175676255808470516636059) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-4486235523010030944364771875 : Int) * 9371426738055589226137570508800 + (-3568538501802687134299898441457 : Int) * 2928570855642371633167990784) * (9371426738055589226137570508800 : Int) = (-17924492175434786156267168441457 : Int) * 2928570855642371633167990784 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)) = N3.frac (-17924492175434786156267168441457) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G013082F03.g.lo = N3.frac (1949572200405) (549755813888) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G013082F03.g.hi = N3.frac (974786100205) (274877906944) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G013082F03.l.lo = N3.frac (3271489916061) (2199023255552) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G013082F03.l.hi = N3.frac (102234059877) (68719476736) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G013082F03.a.lo = N3.frac (1450105591659) (1099511627776) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G013082F03.a.hi = N3.frac (1450105591661) (1099511627776) := by simp only [q11EdgeS005G013082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G013082FE.getD 3 dflt).g.lo = q11EdgeS005G013082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G013082FE.getD 3 dflt).g.lo = N3.frac (1949572200405) (549755813888) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G013082FE.getD 3 dflt).g.hi = q11EdgeS005G013082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G013082FE.getD 3 dflt).g.hi = N3.frac (974786100205) (274877906944) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G013082FE.getD 3 dflt).l.lo = q11EdgeS005G013082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G013082FE.getD 3 dflt).l.lo = N3.frac (3271489916061) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G013082FE.getD 3 dflt).l.hi = q11EdgeS005G013082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G013082FE.getD 3 dflt).l.hi = N3.frac (102234059877) (68719476736) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G013082FE.getD 3 dflt).a.lo = q11EdgeS005G013082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G013082FE.getD 3 dflt).a.lo = N3.frac (1450105591659) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G013082FE.getD 3 dflt).a.hi = q11EdgeS005G013082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G013082FE.getD 3 dflt).a.hi = N3.frac (1450105591661) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (366071356955296454145998848 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-52503084446775000 : Int) * (102234059877 : Int) * (366071356955296454145998848 : Int) = (-670950434882347846193334375 : Int) * 42616314831573569 * 68719476736 := by decide +kernel
  have hBridge623 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) = N3.frac (-670950434882347846193334375) (366071356955296454145998848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-52503084446775000 : Int) * (3271489916061 : Int) * (11714283422569486532671963136 : Int) = (-21470413916215442421519159375 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) = N3.frac (-21470413916215442421519159375) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-2602886096430347301 : Int) * (1450105591661 : Int) * (9371426738055589226137570508800 : Int) = (-3774459682890319472992319456961 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi) = N3.frac (-3774459682890319472992319456961) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-2602886096430347301 : Int) * (1450105591659 : Int) * (9371426738055589226137570508800 : Int) = (-3774459682885113700799458762359 : Int) * 8523262966314713800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo) = N3.frac (-3774459682885113700799458762359) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (366071356955296454145998848 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-670950434882347846193334375 : Int) * 9371426738055589226137570508800 + (-3774459682890319472992319456961 : Int) * 366071356955296454145998848) * (9371426738055589226137570508800 : Int) = (-20950790815878424335541679456961 : Int) * 366071356955296454145998848 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)) = N3.frac (-20950790815878424335541679456961) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-21470413916215442421519159375 : Int) * 9371426738055589226137570508800 + (-3774459682885113700799458762359 : Int) * 11714283422569486532671963136) * (9371426738055589226137570508800 : Int) = (-20950790815857467638014786262359 : Int) * 11714283422569486532671963136 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)) = N3.frac (-20950790815857467638014786262359) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G013082F04.g.lo = N3.frac (1411915995765) (274877906944) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G013082F04.g.hi = N3.frac (5647663983071) (1099511627776) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G013082F04.l.lo = N3.frac (1854438370309) (1099511627776) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G013082F04.l.hi = N3.frac (3708876740621) (2199023255552) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G013082F04.a.lo = N3.frac (750434651661) (549755813888) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G013082F04.a.hi = N3.frac (375217325831) (274877906944) := by simp only [q11EdgeS005G013082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G013082FE.getD 4 dflt).g.lo = q11EdgeS005G013082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G013082FE.getD 4 dflt).g.lo = N3.frac (1411915995765) (274877906944) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G013082FE.getD 4 dflt).g.hi = q11EdgeS005G013082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G013082FE.getD 4 dflt).g.hi = N3.frac (5647663983071) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G013082FE.getD 4 dflt).l.lo = q11EdgeS005G013082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G013082FE.getD 4 dflt).l.lo = N3.frac (1854438370309) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G013082FE.getD 4 dflt).l.hi = q11EdgeS005G013082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G013082FE.getD 4 dflt).l.hi = N3.frac (3708876740621) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G013082FE.getD 4 dflt).a.lo = q11EdgeS005G013082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G013082FE.getD 4 dflt).a.lo = N3.frac (750434651661) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G013082FE.getD 4 dflt).a.hi = q11EdgeS005G013082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G013082FE.getD 4 dflt).a.hi = N3.frac (375217325831) (274877906944) := hBridge665.trans hBridge654
  have hInt667 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-52503084446775000 : Int) * (3708876740621 : Int) * (11714283422569486532671963136 : Int) = (-24340933589437997619368409375 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.hi) = N3.frac (-24340933589437997619368409375) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-52503084446775000 : Int) * (1854438370309 : Int) * (5857141711284743266335981568 : Int) = (-12170466794709154481350434375 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.lo) = N3.frac (-12170466794709154481350434375) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-2602886096430347301 : Int) * (375217325831 : Int) * (2342856684513897306534392627200 : Int) = (-976647960545285309235808432131 : Int) * 8523262966314713800 * 274877906944 := by decide +kernel
  have hBridge681 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.hi) = N3.frac (-976647960545285309235808432131) (2342856684513897306534392627200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-2602886096430347301 : Int) * (750434651661 : Int) * (4685713369027794613068785254400 : Int) = (-1953295921087967732375186516961 : Int) * 8523262966314713800 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.lo) = N3.frac (-1953295921087967732375186516961) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-24340933589437997619368409375 : Int) * 2342856684513897306534392627200 + (-976647960545285309235808432131 : Int) * 11714283422569486532671963136) * (2342856684513897306534392627200 : Int) = (-5844834678432884833109490307131 : Int) * 11714283422569486532671963136 * 2342856684513897306534392627200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.hi)) = N3.frac (-5844834678432884833109490307131) (2342856684513897306534392627200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-12170466794709154481350434375 : Int) * 4685713369027794613068785254400 + (-1953295921087967732375186516961 : Int) * 5857141711284743266335981568) * (4685713369027794613068785254400 : Int) = (-11689669356855291317455534016961 : Int) * 5857141711284743266335981568 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.lo)) = N3.frac (-11689669356855291317455534016961) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G013082E0.g.lo = N3.frac (74779160691) (549755813888) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G013082E0.g.hi = N3.frac (74779160693) (549755813888) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G013082E0.l.lo = N3.frac (167220434453) (549755813888) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G013082E0.l.hi = N3.frac (334440868907) (1099511627776) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G013082E0.a.lo = N3.frac (340632611391) (549755813888) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G013082E0.a.hi = N3.frac (5322384553) (8589934592) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-52503084446775000 : Int) * (334440868907 : Int) * (5857141711284743266335981568 : Int) = (-2194897147834628549240615625 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge707 : (q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) = N3.frac (-2194897147834628549240615625) (5857141711284743266335981568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-52503084446775000 : Int) * (167220434453 : Int) * (2928570855642371633167990784 : Int) = (-1097448573914032831842384375 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge712 : (q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) = N3.frac (-1097448573914032831842384375) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (73214271391059290829199769600 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-2602886096430347301 : Int) * (5322384553 : Int) * (73214271391059290829199769600 : Int) = (-13853560752859348915267641453 : Int) * 8523262966314713800 * 8589934592 := by decide +kernel
  have hBridge717 : (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi) = N3.frac (-13853560752859348915267641453) (73214271391059290829199769600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-2602886096430347301 : Int) * (340632611391 : Int) * (4685713369027794613068785254400 : Int) = (-886627888180395444480698705691 : Int) * 8523262966314713800 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo) = N3.frac (-886627888180395444480698705691) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (5857141711284743266335981568 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (73214271391059290829199769600 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (146428542782118581658399539200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-2194897147834628549240615625 : Int) * 73214271391059290829199769600 + (-13853560752859348915267641453 : Int) * 5857141711284743266335981568) * (146428542782118581658399539200 : Int) = (-82579550201584411561550673531 : Int) * 5857141711284743266335981568 * 73214271391059290829199769600 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)) = N3.frac (-82579550201584411561550673531) (146428542782118581658399539200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-1097448573914032831842384375 : Int) * 4685713369027794613068785254400 + (-886627888180395444480698705691 : Int) * 2928570855642371633167990784) * (4685713369027794613068785254400 : Int) = (-2642545606442847975428513705691 : Int) * 2928570855642371633167990784 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)) = N3.frac (-2642545606442847975428513705691) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G013082E2.g.lo = N3.frac (-336120262337) (1099511627776) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G013082E2.g.hi = N3.frac (-84030065145) (274877906944) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G013082E2.l.lo = N3.frac (1087497962823) (2199023255552) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G013082E2.l.hi = N3.frac (1087497965715) (2199023255552) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G013082E2.a.lo = N3.frac (-457702413985) (549755813888) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G013082E2.a.hi = N3.frac (-14303200437) (17179869184) := by simp only [q11EdgeS005G013082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-52503084446775000 : Int) * (1087497965715 : Int) * (11714283422569486532671963136 : Int) = (-7137124691203833586539890625 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.hi) = N3.frac (-7137124691203833586539890625) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-52503084446775000 : Int) * (1087497962823 : Int) * (11714283422569486532671963136 : Int) = (-7137124672223968559030728125 : Int) * 42616314831573569 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.lo) = N3.frac (-7137124672223968559030728125) (11714283422569486532671963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (146428542782118581658399539200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-2602886096430347301 : Int) * (-14303200437 : Int) * (146428542782118581658399539200 : Int) = (37229601551923767655724970537 : Int) * 8523262966314713800 * 17179869184 := by decide +kernel
  have hBridge753 : (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.hi) = N3.frac (37229601551923767655724970537) (146428542782118581658399539200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (937142673805558922613757050880 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-2602886096430347301 : Int) * (-457702413985 : Int) * (937142673805558922613757050880 : Int) = (238269449932832690215925880897 : Int) * 8523262966314713800 * 549755813888 := by decide +kernel
  have hBridge758 : (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.lo) = N3.frac (238269449932832690215925880897) (937142673805558922613757050880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (146428542782118581658399539200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (292857085564237163316799078400 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-7137124691203833586539890625 : Int) * 146428542782118581658399539200 + (37229601551923767655724970537 : Int) * 11714283422569486532671963136) * (292857085564237163316799078400 : Int) = (-103968914176248304352047324551 : Int) * 11714283422569486532671963136 * 146428542782118581658399539200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.hi)) = N3.frac (-103968914176248304352047324551) (292857085564237163316799078400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (11714283422569486532671963136 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (937142673805558922613757050880 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (937142673805558922613757050880 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-7137124672223968559030728125 : Int) * 937142673805558922613757050880 + (238269449932832690215925880897 : Int) * 11714283422569486532671963136) * (937142673805558922613757050880 : Int) = (-332700523845084794506532369103 : Int) * 11714283422569486532671963136 * 937142673805558922613757050880 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.lo)) = N3.frac (-332700523845084794506532369103) (937142673805558922613757050880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-3661340186587560497972458467009 : Int) * 9371426738055589226137570508800 - (-2914181674426700857903852976247 : Int) * 9371426738055589226137570508800) * (4685713369027794613068785254400 : Int) = (-373579256080429820034302745381 : Int) * 9371426738055589226137570508800 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))) = N3.frac (-373579256080429820034302745381) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-3661340186367092079547820272407 : Int) * 9371426738055589226137570508800 - (-2914181679697966000108246170849 : Int) * 9371426738055589226137570508800) * (4685713369027794613068785254400 : Int) = (-373579253334563039719787050779 : Int) * 9371426738055589226137570508800 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))) = N3.frac (-373579253334563039719787050779) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-373579256080429820034302745381 : Int) * (146428542782118581658399539200000000000000 : Int) = (-871684930854336246746706405889 : Int) * 93750000000 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)))) = N3.frac (-871684930854336246746706405889) (146428542782118581658399539200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-373579253334563039719787050779 : Int) * (146428542782118581658399539200000000000000 : Int) = (-871684924447313759346169785151 : Int) * 93750000000 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)))) = N3.frac (-871684924447313759346169785151) (146428542782118581658399539200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 146428542782118581658399539200000000000000 + (-871684930854336246746706405889 : Int) * 1) * (146428542782118581658399539200000000000000 : Int) = (-871684930854336246746706405889 : Int) * 1 * 146428542782118581658399539200000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) = N3.frac (-871684930854336246746706405889) (146428542782118581658399539200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 146428542782118581658399539200000000000000 + (-871684924447313759346169785151 : Int) * 1) * (146428542782118581658399539200000000000000 : Int) = (-871684924447313759346169785151 : Int) * 1 * 146428542782118581658399539200000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) = N3.frac (-871684924447313759346169785151) (146428542782118581658399539200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-2914181679697966000108246170849 : Int) * 4685713369027794613068785254400 - (-1122072206539425168596907071727 : Int) * 9371426738055589226137570508800) * (1874285347611117845227514101760 : Int) = (-134007453323823132582886405479 : Int) * 9371426738055589226137570508800 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))) = N3.frac (-134007453323823132582886405479) (1874285347611117845227514101760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-2914181674426700857903852976247 : Int) * 1171428342256948653267196313600 - (-280518051646007630562689354757 : Int) * 9371426738055589226137570508800) * (9371426738055589226137570508800 : Int) = (-670037261258639813402338138191 : Int) * 9371426738055589226137570508800 * 1171428342256948653267196313600 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))) = N3.frac (-670037261258639813402338138191) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-134007453323823132582886405479 : Int) * (1 : Int) = (0 : Int) * 1 * 1874285347611117845227514101760 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-670037261258639813402338138191 : Int) * (1 : Int) = (0 : Int) * 1 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-871684930854336246746706405889 : Int) * 1 + (0 : Int) * 146428542782118581658399539200000000000000) * (146428542782118581658399539200000000000000 : Int) = (-871684930854336246746706405889 : Int) * 146428542782118581658399539200000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) = N3.frac (-871684930854336246746706405889) (146428542782118581658399539200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-871684924447313759346169785151 : Int) * 1 + (0 : Int) * 146428542782118581658399539200000000000000) * (146428542782118581658399539200000000000000 : Int) = (-871684924447313759346169785151 : Int) * 146428542782118581658399539200000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) = N3.frac (-871684924447313759346169785151) (146428542782118581658399539200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-280518051646007630562689354757 : Int) * 9371426738055589226137570508800 - (-1678226258431377342298388459469 : Int) * 1171428342256948653267196313600) * (9371426738055589226137570508800 : Int) = (-565918154736683702203126378587 : Int) * 1171428342256948653267196313600 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))) = N3.frac (-565918154736683702203126378587) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-1122072206539425168596907071727 : Int) * 9371426738055589226137570508800 - (-1678226258457584348269959154071 : Int) * 4685713369027794613068785254400) * (9371426738055589226137570508800 : Int) = (-565918154621265988923854989383 : Int) * 4685713369027794613068785254400 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))) = N3.frac (-565918154621265988923854989383) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (46857133690277946130687852544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-565918154736683702203126378587 : Int) * (46857133690277946130687852544000000000000 : Int) = (-812678513702442875314826209246633334837 : Int) * 15000000000 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)))) = N3.frac (-812678513702442875314826209246633334837) (46857133690277946130687852544000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (46857133690277946130687852544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-565918154621265988923854989383 : Int) * (46857133690277946130687852544000000000000 : Int) = (-812678513536698951219696140208716970633 : Int) * 15000000000 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)))) = N3.frac (-812678513536698951219696140208716970633) (46857133690277946130687852544000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (46857133690277946130687852544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-871684930854336246746706405889 : Int) * 46857133690277946130687852544000000000000 + (-812678513702442875314826209246633334837 : Int) * 146428542782118581658399539200000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-20316962849534551329705345205139484618037 : Int) * 146428542782118581658399539200000000000000 * 46857133690277946130687852544000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) = N3.frac (-20316962849534551329705345205139484618037) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (46857133690277946130687852544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-871684924447313759346169785151 : Int) * 46857133690277946130687852544000000000000 + (-812678513536698951219696140208716970633 : Int) * 146428542782118581658399539200000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-20316962845390953176070913579987282547033 : Int) * 146428542782118581658399539200000000000000 * 46857133690277946130687852544000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) = N3.frac (-20316962845390953176070913579987282547033) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (228571383855014371369209036800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-1678226258457584348269959154071 : Int) * 228571383855014371369209036800 - (-30249109742463918201640427319 : Int) * 9371426738055589226137570508800) * (1171428342256948653267196313600 : Int) = (-54751594877070462750337704249 : Int) * 9371426738055589226137570508800 * 228571383855014371369209036800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))) = N3.frac (-54751594877070462750337704249) (1171428342256948653267196313600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-1678226258431377342298388459469 : Int) * 9371426738055589226137570508800 - (-1240213499456727035349473214681 : Int) * 9371426738055589226137570508800) * (2342856684513897306534392627200 : Int) = (-109503189743662576737228811197 : Int) * 9371426738055589226137570508800 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))) = N3.frac (-109503189743662576737228811197) (2342856684513897306534392627200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-54751594877070462750337704249 : Int) * (146428542782118581658399539200000000000000 : Int) = (-3776749219314463902834805839921608637907 : Int) * 375000000000 * 1171428342256948653267196313600 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)))) = N3.frac (-3776749219314463902834805839921608637907) (146428542782118581658399539200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-109503189743662576737228811197 : Int) * (292857085564237163316799078400000000000000 : Int) = (-7553498437906134330869392947650241507071 : Int) * 375000000000 * 2342856684513897306534392627200 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)))) = N3.frac (-7553498437906134330869392947650241507071) (292857085564237163316799078400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-20316962849534551329705345205139484618037 : Int) * 146428542782118581658399539200000000000000 + (-3776749219314463902834805839921608637907 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-50530956604050262552383791924512353721293 : Int) * 1171428342256948653267196313600000000000000 * 146428542782118581658399539200000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) = N3.frac (-50530956604050262552383791924512353721293) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-20316962845390953176070913579987282547033 : Int) * 292857085564237163316799078400000000000000 + (-7553498437906134330869392947650241507071 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-50530956597015490499548485370588248575317 : Int) * 1171428342256948653267196313600000000000000 * 292857085564237163316799078400000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) = N3.frac (-50530956597015490499548485370588248575317) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (57142845963753592842302259200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-1240213499456727035349473214681 : Int) * 1874285347611117845227514101760 - (-189293847443402056404736339161 : Int) * 9371426738055589226137570508800) * (57142845963753592842302259200 : Int) = (-1791123550242175325157265359 : Int) * 9371426738055589226137570508800 * 1874285347611117845227514101760 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))) = N3.frac (-1791123550242175325157265359) (57142845963753592842302259200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (228571383855014371369209036800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-30249109742463918201640427319 : Int) * 9371426738055589226137570508800 - (-946469237232716671105897390407 : Int) * 228571383855014371369209036800) * (1171428342256948653267196313600 : Int) = (-36718032776037996895170016209 : Int) * 228571383855014371369209036800 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))) = N3.frac (-36718032776037996895170016209) (1171428342256948653267196313600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (57142845963753592842302259200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (142857114909383982105755648000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-1791123550242175325157265359 : Int) * (142857114909383982105755648000000000000 : Int) = (-3114813908012836774866062862519634161 : Int) * 7500000000 * 57142845963753592842302259200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)))) = N3.frac (-3114813908012836774866062862519634161) (142857114909383982105755648000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (2928570855642371633167990784000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-36718032776037996895170016209 : Int) * (2928570855642371633167990784000000000000 : Int) = (-63853685107434691499882558310333971311 : Int) * 7500000000 * 1171428342256948653267196313600 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)))) = N3.frac (-63853685107434691499882558310333971311) (2928570855642371633167990784000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (142857114909383982105755648000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-50530956604050262552383791924512353721293 : Int) * 142857114909383982105755648000000000000 + (-3114813908012836774866062862519634161 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-76072430649755524106285507397173353841493 : Int) * 1171428342256948653267196313600000000000000 * 142857114909383982105755648000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))))) = N3.frac (-76072430649755524106285507397173353841493) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (2928570855642371633167990784000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-50530956597015490499548485370588248575317 : Int) * 2928570855642371633167990784000000000000 + (-63853685107434691499882558310333971311 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-76072430639989367099501508694721837099717 : Int) * 1171428342256948653267196313600000000000000 * 2928570855642371633167990784000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))))) = N3.frac (-76072430639989367099501508694721837099717) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-946469237232716671105897390407 : Int) * 4685713369027794613068785254400 - (-401447277623538548710676628957 : Int) * 9371426738055589226137570508800) * (9371426738055589226137570508800 : Int) = (-143574681985639573684544132493 : Int) * 9371426738055589226137570508800 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo))) = N3.frac (-143574681985639573684544132493) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-189293847443402056404736339161 : Int) * 2342856684513897306534392627200 - (-200723638819633602959400363129 : Int) * 1874285347611117845227514101760) * (9371426738055589226137570508800 : Int) = (-143574681938475870186080243289 : Int) * 1874285347611117845227514101760 * 2342856684513897306534392627200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi))) = N3.frac (-143574681938475870186080243289) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-143574681985639573684544132493 : Int) * (292857085564237163316799078400000000000000 : Int) = (-3848505066427816248661566120740637982261 : Int) * 93750000000 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)))) = N3.frac (-3848505066427816248661566120740637982261) (292857085564237163316799078400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-143574681938475870186080243289 : Int) * (292857085564237163316799078400000000000000 : Int) = (-3848505065163597868686381398300266925153 : Int) * 93750000000 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)))) = N3.frac (-3848505065163597868686381398300266925153) (292857085564237163316799078400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-76072430649755524106285507397173353841493 : Int) * 292857085564237163316799078400000000000000 + (-3848505066427816248661566120740637982261 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-91466450915466789100931771880135905770537 : Int) * 1171428342256948653267196313600000000000000 * 292857085564237163316799078400000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo))))) = N3.frac (-91466450915466789100931771880135905770537) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-76072430639989367099501508694721837099717 : Int) * 292857085564237163316799078400000000000000 + (-3848505065163597868686381398300266925153 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-91466450900643758574247034287922904800329 : Int) * 1171428342256948653267196313600000000000000 * 292857085564237163316799078400000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi))))) = N3.frac (-91466450900643758574247034287922904800329) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-200723638819633602959400363129 : Int) * 1874285347611117845227514101760 - (-160856552467841028188656581603 : Int) * 2342856684513897306534392627200) * (9371426738055589226137570508800 : Int) = (1388207060670729105681455499 : Int) * 2342856684513897306534392627200 * 1874285347611117845227514101760 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo))) = N3.frac (1388207060670729105681455499) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-401447277623538548710676628957 : Int) * 9371426738055589226137570508800 - (-804282762585925101591308602617 : Int) * 4685713369027794613068785254400) * (9371426738055589226137570508800 : Int) = (1388207338848004169955344703 : Int) * 4685713369027794613068785254400 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi))) = N3.frac (1388207338848004169955344703) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (1388207060670729105681455499 : Int) * (292857085564237163316799078400000000000000 : Int) = (43381470645497548865655241308522848167 : Int) * 93750000000 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)))) = N3.frac (43381470645497548865655241308522848167) (292857085564237163316799078400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (1388207338848004169955344703 : Int) * (292857085564237163316799078400000000000000 : Int) = (43381479338537394531488520578764885099 : Int) * 93750000000 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)))) = N3.frac (43381479338537394531488520578764885099) (292857085564237163316799078400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-91466450915466789100931771880135905770537 : Int) * 292857085564237163316799078400000000000000 + (43381470645497548865655241308522848167 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-91292925032884798905469150914901814377869 : Int) * 1171428342256948653267196313600000000000000 * 292857085564237163316799078400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo))))) = N3.frac (-91292925032884798905469150914901814377869) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-91466450900643758574247034287922904800329 : Int) * 292857085564237163316799078400000000000000 + (43381479338537394531488520578764885099 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-91292924983289608996121080205607845259933 : Int) * 1171428342256948653267196313600000000000000 * 292857085564237163316799078400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi))))) = N3.frac (-91292924983289608996121080205607845259933) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-804282762585925101591308602617 : Int) * 9371426738055589226137570508800 - (-936219023871754581188066384031 : Int) * 9371426738055589226137570508800) * (4685713369027794613068785254400 : Int) = (65968130642914739798378890707 : Int) * 9371426738055589226137570508800 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))) = N3.frac (65968130642914739798378890707) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (114285691927507185684604518400 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-160856552467841028188656581603 : Int) * 9371426738055589226137570508800 - (-936219025551808747233049578633 : Int) * 1874285347611117845227514101760) * (114285691927507185684604518400 : Int) = (1608978819665897637680081349 : Int) * 1874285347611117845227514101760 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))) = N3.frac (1608978819665897637680081349) (114285691927507185684604518400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (65968130642914739798378890707 : Int) * (146428542782118581658399539200000000000000 : Int) = (2061504082569096241818368754660957036431 : Int) * 93750000000 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo)))) = N3.frac (2061504082569096241818368754660957036431) (146428542782118581658399539200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (114285691927507185684604518400 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (3571427872734599552643891200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (1608978819665897637680081349 : Int) * (3571427872734599552643891200000000000000 : Int) = (50280588114022974904280576277023306217 : Int) * 93750000000 * 114285691927507185684604518400 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi)))) = N3.frac (50280588114022974904280576277023306217) (3571427872734599552643891200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (146428542782118581658399539200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-91292925032884798905469150914901814377869 : Int) * 146428542782118581658399539200000000000000 + (2061504082569096241818368754660957036431 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-74800892372332028970922200877614158086421 : Int) * 1171428342256948653267196313600000000000000 * 146428542782118581658399539200000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))))) = N3.frac (-74800892372332028970922200877614158086421) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (3571427872734599552643891200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-91292924983289608996121080205607845259933 : Int) * 3571427872734599552643891200000000000000 + (50280588114022974904280576277023306217 : Int) * 1171428342256948653267196313600000000000000) * (1171428342256948653267196313600000000000000 : Int) = (-74800892081890073227517051186744200820757 : Int) * 1171428342256948653267196313600000000000000 * 3571427872734599552643891200000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))))) = N3.frac (-74800892081890073227517051186744200820757) (1171428342256948653267196313600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (93714267380555892261375705088 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-6984417774483418088659235145981 : Int) * 4685713369027794613068785254400 - (-4281291744255720009804053063631 : Int) * 4685713369027794613068785254400) * (93714267380555892261375705088 : Int) = (-54062520604553961577103641647 : Int) * 4685713369027794613068785254400 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo))) = N3.frac (-54062520604553961577103641647) (93714267380555892261375705088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (117142834225694865326719631360 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-174610444361823493497394713717 : Int) * 1171428342256948653267196313600 - (-1070322936246372653872079290233 : Int) * 117142834225694865326719631360) * (1171428342256948653267196313600 : Int) = (-675781507371862281101867846937 : Int) * 117142834225694865326719631360 * 1171428342256948653267196313600 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi))) = N3.frac (-675781507371862281101867846937) (1171428342256948653267196313600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (93714267380555892261375705088 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (5857141711284743266335981568000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-54062520604553961577103641647 : Int) * (5857141711284743266335981568000000000000 : Int) = (-2629405310135400805170139883690311374259 : Int) * 187500000000 * 93714267380555892261375705088 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)))) = N3.frac (-2629405310135400805170139883690311374259) (5857141711284743266335981568000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (73214271391059290829199769600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-675781507371862281101867846937 : Int) * (73214271391059290829199769600000000000000 : Int) = (-32867566367691752655051618097268923702389 : Int) * 187500000000 * 1171428342256948653267196313600 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)))) = N3.frac (-32867566367691752655051618097268923702389) (73214271391059290829199769600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (5857141711284743266335981568000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (5857141711284743266335981568000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 5857141711284743266335981568000000000000 + (-2629405310135400805170139883690311374259 : Int) * 1) * (5857141711284743266335981568000000000000 : Int) = (-2629405310135400805170139883690311374259 : Int) * 1 * 5857141711284743266335981568000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo))))) = N3.frac (-2629405310135400805170139883690311374259) (5857141711284743266335981568000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (73214271391059290829199769600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (73214271391059290829199769600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 73214271391059290829199769600000000000000 + (-32867566367691752655051618097268923702389 : Int) * 1) * (73214271391059290829199769600000000000000 : Int) = (-32867566367691752655051618097268923702389 : Int) * 1 * 73214271391059290829199769600000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi))))) = N3.frac (-32867566367691752655051618097268923702389) (73214271391059290829199769600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (117142834225694865326719631360 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-17924492175676255808470516636059 : Int) * 117142834225694865326719631360 - (-174610444361823493497394713717 : Int) * 9371426738055589226137570508800) * (9371426738055589226137570508800 : Int) = (-3955656626730376328678939538699 : Int) * 9371426738055589226137570508800 * 117142834225694865326719631360 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo))) = N3.frac (-3955656626730376328678939538699) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-17924492175434786156267168441457 : Int) * 4685713369027794613068785254400 - (-6984417774483418088659235145981 : Int) * 9371426738055589226137570508800) * (1874285347611117845227514101760 : Int) = (-791131325293589995789739629899 : Int) * 9371426738055589226137570508800 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi))) = N3.frac (-791131325293589995789739629899) (1874285347611117845227514101760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (937142673805558922613757050880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-3955656626730376328678939538699 : Int) * (937142673805558922613757050880000000000000 : Int) = (-85979977837246508210264407367663205672373 : Int) * 300000000000 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)))) = N3.frac (-85979977837246508210264407367663205672373) (937142673805558922613757050880000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (187428534761111784522751410176000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-791131325293589995789739629899 : Int) * (187428534761111784522751410176000000000000 : Int) = (-17195995566308484131187896434973980134773 : Int) * 300000000000 * 1874285347611117845227514101760 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)))) = N3.frac (-17195995566308484131187896434973980134773) (187428534761111784522751410176000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (5857141711284743266335981568000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (937142673805558922613757050880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (937142673805558922613757050880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-2629405310135400805170139883690311374259 : Int) * 937142673805558922613757050880000000000000 + (-85979977837246508210264407367663205672373 : Int) * 5857141711284743266335981568000000000000) * (937142673805558922613757050880000000000000 : Int) = (-506684827458910637037486788758113025553813 : Int) * 5857141711284743266335981568000000000000 * 937142673805558922613757050880000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo))))) = N3.frac (-506684827458910637037486788758113025553813) (937142673805558922613757050880000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (73214271391059290829199769600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (187428534761111784522751410176000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-32867566367691752655051618097268923702389 : Int) * 187428534761111784522751410176000000000000 + (-17195995566308484131187896434973980134773 : Int) * 73214271391059290829199769600000000000000) * (4685713369027794613068785254400000000000000 : Int) = (-2533424136689984273203000969099560620322221 : Int) * 73214271391059290829199769600000000000000 * 187428534761111784522751410176000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi))))) = N3.frac (-2533424136689984273203000969099560620322221) (4685713369027794613068785254400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (585714171128474326633598156800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-20950790815878424335541679456961 : Int) * 9371426738055589226137570508800 - (-17924492175434786156267168441457 : Int) * 9371426738055589226137570508800) * (585714171128474326633598156800 : Int) = (-189143665027727386204656938469 : Int) * 9371426738055589226137570508800 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo))) = N3.frac (-189143665027727386204656938469) (585714171128474326633598156800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (93714267380555892261375705088 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-20950790815857467638014786262359 : Int) * 9371426738055589226137570508800 - (-17924492175676255808470516636059 : Int) * 9371426738055589226137570508800) * (93714267380555892261375705088 : Int) = (-30262986401812118295442696263 : Int) * 9371426738055589226137570508800 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi))) = N3.frac (-30262986401812118295442696263) (93714267380555892261375705088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (585714171128474326633598156800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-189143665027727386204656938469 : Int) * (292857085564237163316799078400000000000000 : Int) = (-421635008324797980656355219325385240241 : Int) * 500000000000 * 585714171128474326633598156800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)))) = N3.frac (-421635008324797980656355219325385240241) (292857085564237163316799078400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (93714267380555892261375705088 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (46857133690277946130687852544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-30262986401812118295442696263 : Int) * (46857133690277946130687852544000000000000 : Int) = (-67461601326117724904936034785909912907 : Int) * 500000000000 * 93714267380555892261375705088 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)))) = N3.frac (-67461601326117724904936034785909912907) (46857133690277946130687852544000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (937142673805558922613757050880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (292857085564237163316799078400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-506684827458910637037486788758113025553813 : Int) * 292857085564237163316799078400000000000000 + (-421635008324797980656355219325385240241 : Int) * 937142673805558922613757050880000000000000) * (4685713369027794613068785254400000000000000 : Int) = (-2540170297427749952877935627299771291612921 : Int) * 937142673805558922613757050880000000000000 * 292857085564237163316799078400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo))))) = N3.frac (-2540170297427749952877935627299771291612921) (4685713369027794613068785254400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (46857133690277946130687852544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-2533424136689984273203000969099560620322221 : Int) * 46857133690277946130687852544000000000000 + (-67461601326117724904936034785909912907 : Int) * 4685713369027794613068785254400000000000000) * (4685713369027794613068785254400000000000000 : Int) = (-2540170296822596045693494572578151611612921 : Int) * 4685713369027794613068785254400000000000000 * 46857133690277946130687852544000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi))))) = N3.frac (-2540170296822596045693494572578151611612921) (4685713369027794613068785254400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-5844834678432884833109490307131 : Int) * 9371426738055589226137570508800 - (-20950790815857467638014786262359 : Int) * 2342856684513897306534392627200) * (1874285347611117845227514101760 : Int) = (-485709579574814338884634993233 : Int) * 2342856684513897306534392627200 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo))) = N3.frac (-485709579574814338884634993233) (1874285347611117845227514101760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-11689669356855291317455534016961 : Int) * 9371426738055589226137570508800 - (-20950790815878424335541679456961 : Int) * 4685713369027794613068785254400) * (9371426738055589226137570508800 : Int) = (-2428547897832158299369388576961 : Int) * 4685713369027794613068785254400 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi))) = N3.frac (-2428547897832158299369388576961) (9371426738055589226137570508800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (1874285347611117845227514101760 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-485709579574814338884634993233 : Int) * (1 : Int) = (0 : Int) * 1 * 1874285347611117845227514101760 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-2428547897832158299369388576961 : Int) * (1 : Int) = (0 : Int) * 1 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-2540170297427749952877935627299771291612921 : Int) * 1 + (0 : Int) * 4685713369027794613068785254400000000000000) * (4685713369027794613068785254400000000000000 : Int) = (-2540170297427749952877935627299771291612921 : Int) * 4685713369027794613068785254400000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo))))) = N3.frac (-2540170297427749952877935627299771291612921) (4685713369027794613068785254400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-2540170296822596045693494572578151611612921 : Int) * 1 + (0 : Int) * 4685713369027794613068785254400000000000000) * (4685713369027794613068785254400000000000000 : Int) = (-2540170296822596045693494572578151611612921 : Int) * 4685713369027794613068785254400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi))))) = N3.frac (-2540170296822596045693494572578151611612921) (4685713369027794613068785254400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-3661340186587560497972458467009 : Int) * 9371426738055589226137570508800 - (-936219023871754581188066384031 : Int) * 9371426738055589226137570508800) * (4685713369027794613068785254400 : Int) = (-1362560581357902958392196041489 : Int) * 9371426738055589226137570508800 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))) = N3.frac (-1362560581357902958392196041489) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (9371426738055589226137570508800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-3661340186367092079547820272407 : Int) * 9371426738055589226137570508800 - (-936219025551808747233049578633 : Int) * 9371426738055589226137570508800) * (4685713369027794613068785254400 : Int) = (-1362560580407641666157385346887 : Int) * 9371426738055589226137570508800 * 9371426738055589226137570508800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))) = N3.frac (-1362560580407641666157385346887) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (146428542782118581658399539200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (937142673805558922613757050880 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-82579550201584411561550673531 : Int) * 937142673805558922613757050880 - (-332700523845084794506532369103 : Int) * 146428542782118581658399539200) * (4685713369027794613068785254400 : Int) = (-979042987225277197436959707477 : Int) * 146428542782118581658399539200 * 937142673805558922613757050880 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.lo))) = N3.frac (-979042987225277197436959707477) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (292857085564237163316799078400 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (187428534761111784522751410176 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-2642545606442847975428513705691 : Int) * 292857085564237163316799078400 - (-103968914176248304352047324551 : Int) * 4685713369027794613068785254400) * (187428534761111784522751410176 : Int) = (-39161719184915004231830260515 : Int) * 4685713369027794613068785254400 * 292857085564237163316799078400 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.hi))) = N3.frac (-39161719184915004231830260515) (187428534761111784522751410176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-1362560581357902958392196041489 : Int) * 4685713369027794613068785254400 + (-979042987225277197436959707477 : Int) * 4685713369027794613068785254400) * (2342856684513897306534392627200 : Int) = (-1170801784291590077914577874483 : Int) * 4685713369027794613068785254400 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.lo)))) = N3.frac (-1170801784291590077914577874483) (2342856684513897306534392627200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (187428534761111784522751410176 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-1362560580407641666157385346887 : Int) * 187428534761111784522751410176 + (-39161719184915004231830260515 : Int) * 4685713369027794613068785254400) * (2342856684513897306534392627200 : Int) = (-1170801780015258385976570929881 : Int) * 4685713369027794613068785254400 * 187428534761111784522751410176 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.hi)))) = N3.frac (-1170801780015258385976570929881) (2342856684513897306534392627200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (2724783228099517480960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-52503084446775000 : Int) * (157148464642155793327314923 : Int) * (2724783228099517480960000000000000000 : Int) = (-8049540594915259364536399473691372413 : Int) * 42616314831573569 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G013082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-8049540594915259364536399473691372413) (2724783228099517480960000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (893728898816641733754880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-52503084446775000 : Int) * (1257187716482548928405104471 : Int) * (893728898816641733754880000000000000000 : Int) = (-2640249313757259718146159342315164561241 : Int) * 42616314831573569 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G013082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-2640249313757259718146159342315164561241) (893728898816641733754880000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (1171428342256948653267196313600 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-1070322936246372653872079290233 : Int) * 4685713369027794613068785254400 - (-2642545606442847975428513705691 : Int) * 1171428342256948653267196313600) * (4685713369027794613068785254400 : Int) = (-1638746138542642640059803455241 : Int) * 1171428342256948653267196313600 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo))) = N3.frac (-1638746138542642640059803455241) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (146428542782118581658399539200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-4281291744255720009804053063631 : Int) * 146428542782118581658399539200 - (-82579550201584411561550673531 : Int) * 4685713369027794613068785254400) * (4685713369027794613068785254400 : Int) = (-1638746137805018839834431510639 : Int) * 4685713369027794613068785254400 * 146428542782118581658399539200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi))) = N3.frac (-1638746137805018839834431510639) (4685713369027794613068785254400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (2724783228099517480960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-8049540594915259364536399473691372413 : Int) * 4685713369027794613068785254400 + (-1638746138542642640059803455241 : Int) * 2724783228099517480960000000000000000) * (28599324762132535480156160000000000000000 : Int) = (-94490090746233996372570310199357076487473 : Int) * 2724783228099517480960000000000000000 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)))) = N3.frac (-94490090746233996372570310199357076487473) (28599324762132535480156160000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (893728898816641733754880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (4685713369027794613068785254400 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-2640249313757259718146159342315164561241 : Int) * 4685713369027794613068785254400 + (-1638746137805018839834431510639 : Int) * 893728898816641733754880000000000000000) * (28599324762132535480156160000000000000000 : Int) = (-94490090697733646673025924092262756194087 : Int) * 893728898816641733754880000000000000000 * 4685713369027794613068785254400 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)))) = N3.frac (-94490090697733646673025924092262756194087) (28599324762132535480156160000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-94490090746233996372570310199357076487473 : Int) * 1 + (0 : Int) * 28599324762132535480156160000000000000000) * (28599324762132535480156160000000000000000 : Int) = (-94490090746233996372570310199357076487473 : Int) * 28599324762132535480156160000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)))) + (0 : Rat)) = N3.frac (-94490090746233996372570310199357076487473) (28599324762132535480156160000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-94490090697733646673025924092262756194087 : Int) * 1 + (0 : Int) * 28599324762132535480156160000000000000000) * (28599324762132535480156160000000000000000 : Int) = (-94490090697733646673025924092262756194087 : Int) * 28599324762132535480156160000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)))) + (0 : Rat)) = N3.frac (-94490090697733646673025924092262756194087) (28599324762132535480156160000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-1170801784291590077914577874483 : Int) * 28599324762132535480156160000000000000000 - (-94490090697733646673025924092262756194087 : Int) * 2342856684513897306534392627200) * (28599324762132535480156160000000000000000 : Int) = (80198076729330447479732737147890197600337 : Int) * 2342856684513897306534392627200 * 28599324762132535480156160000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.lo)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)))) + (0 : Rat))) = N3.frac (80198076729330447479732737147890197600337) (28599324762132535480156160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (2342856684513897306534392627200 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-1170801780015258385976570929881 : Int) * 28599324762132535480156160000000000000000 - (-94490090746233996372570310199357076487473 : Int) * 2342856684513897306534392627200) * (28599324762132535480156160000000000000000 : Int) = (80198076830032111778129747090458150706223 : Int) * 2342856684513897306534392627200 * 28599324762132535480156160000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.hi)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)))) + (0 : Rat))) = N3.frac (80198076830032111778129747090458150706223) (28599324762132535480156160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (585714171128474326633598156800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-74800892372332028970922200877614158086421 : Int) * (585714171128474326633598156800000000000000 : Int) = (-74800892372332028970922200877614158086421 : Int) * 1 * 1171428342256948653267196313600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo)))))) = N3.frac (-74800892372332028970922200877614158086421) (585714171128474326633598156800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (1171428342256948653267196313600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (585714171128474326633598156800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-74800892081890073227517051186744200820757 : Int) * (585714171128474326633598156800000000000000 : Int) = (-74800892081890073227517051186744200820757 : Int) * 1 * 1171428342256948653267196313600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi)))))) = N3.frac (-74800892081890073227517051186744200820757) (585714171128474326633598156800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (585714171128474326633598156800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (14642854278211858165839953920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((80198076729330447479732737147890197600337 : Int) * 585714171128474326633598156800000000000000 - (-74800892081890073227517051186744200820757 : Int) * 28599324762132535480156160000000000000000) * (14642854278211858165839953920000000000000000 : Int) = (42931437587464440940311087699388386191891469 : Int) * 28599324762132535480156160000000000000000 * 585714171128474326633598156800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.lo)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))))))) = N3.frac (42931437587464440940311087699388386191891469) (14642854278211858165839953920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (28599324762132535480156160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (585714171128474326633598156800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (14642854278211858165839953920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((80198076830032111778129747090458150706223 : Int) * 585714171128474326633598156800000000000000 - (-74800892372332028970922200877614158086421 : Int) * 28599324762132535480156160000000000000000) * (14642854278211858165839953920000000000000000 : Int) = (42931437646284741954675485532254927113746701 : Int) * 28599324762132535480156160000000000000000 * 585714171128474326633598156800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.hi)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))))))) = N3.frac (42931437646284741954675485532254927113746701) (14642854278211858165839953920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (14642854278211858165839953920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((42931437587464440940311087699388386191891469 : Int) * 4685713369027794613068785254400000000000000 - (-2540170296822596045693494572578151611612921 : Int) * 14642854278211858165839953920000000000000000) * (117142834225694865326719631360000000000000000 : Int) = (406955758120280428664826065909560879825454777 : Int) * 14642854278211858165839953920000000000000000 * 4685713369027794613068785254400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.lo)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)))))) = N3.frac (406955758120280428664826065909560879825454777) (117142834225694865326719631360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (14642854278211858165839953920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (4685713369027794613068785254400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((42931437646284741954675485532254927113746701 : Int) * 4685713369027794613068785254400000000000000 - (-2540170297427749952877935627299771291612921 : Int) * 14642854278211858165839953920000000000000000) * (117142834225694865326719631360000000000000000 : Int) = (406955758605971684459352274940533699200296633 : Int) * 14642854278211858165839953920000000000000000 * 4685713369027794613068785254400000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.hi)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)))))) = N3.frac (406955758605971684459352274940533699200296633) (117142834225694865326719631360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (225562987231 : Int) * (549755813888 : Int) = (225562987231 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G013082FS48.d.lo) = N3.frac (225562987231) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (225562988075 : Int) * (549755813888 : Int) = (225562988075 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G013082FS48.d.hi) = N3.frac (225562988075) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((406955758120280428664826065909560879825454777 : Int) * 549755813888 - (225562988075 : Int) * 117142834225694865326719631360000000000000000) * (117142834225694865326719631360000000000000000 : Int) = (358892441549507055775665117534560879825454777 : Int) * 117142834225694865326719631360000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.lo)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G013082FS48.d.hi)) = N3.frac (358892441549507055775665117534560879825454777) (117142834225694865326719631360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((406955758605971684459352274940533699200296633 : Int) * 549755813888 - (225562987231 : Int) * 117142834225694865326719631360000000000000000) * (117142834225694865326719631360000000000000000 : Int) = (358892442215039160159431787745533699200296633 : Int) * 117142834225694865326719631360000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.hi)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G013082FS48.d.lo)) = N3.frac (358892442215039160159431787745533699200296633) (117142834225694865326719631360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G013082D.lo = N3.frac (358892441549507055775665117534560879825454777) (117142834225694865326719631360000000000000000) := by simp only [q11EdgeS005G013082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G013082D.hi = N3.frac (358892442215039160159431787745533699200296633) (117142834225694865326719631360000000000000000) := by simp only [q11EdgeS005G013082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (358892441549507055775665117534560879825454777 : Int) * 117142834225694865326719631360000000000000000 = (358892441549507055775665117534560879825454777 : Int) * 117142834225694865326719631360000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.lo)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G013082FS48.d.hi)) = q11EdgeS005G013082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (117142834225694865326719631360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (358892442215039160159431787745533699200296633 : Int) * 117142834225694865326719631360000000000000000 = (358892442215039160159431787745533699200296633 : Int) * 117142834225694865326719631360000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E2.l.hi) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E2.a.hi)))) - (((q11EdgeS005G013082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * q11EdgeS005G013082E0.l.lo) + (q11EdgeS005G013082Yp * q11EdgeS005G013082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 0 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 5 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 6 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 7 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082PE.getD 8 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 0 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 1 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 2 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 4 dflt).l.hi) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G013082Xp * (q11EdgeS005G013082FE.getD 3 dflt).l.lo) + (q11EdgeS005G013082Yp * (q11EdgeS005G013082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G013082FS48.d.lo)) = q11EdgeS005G013082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G013082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G013082C q11LiteralS005G013082S = q11EdgeS005G013082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G013082C q11LiteralS005G013082S q11EdgeS005G013082X q11EdgeS005G013082Y q11EdgeS005G013082PE q11EdgeS005G013082FE q11EdgeS005G013082E0 q11EdgeS005G013082E2 q11LiteralS005G013082FS48 q11EdgeS005G013082W
    q11EdgeS005G013082X_exact q11EdgeS005G013082Y_exact q11EdgeS005G013082PE_exact q11EdgeS005G013082FE_exact q11EdgeS005G013082E0_exact q11EdgeS005G013082E2_exact q11LiteralS005G013082FS48_exact q11EdgeS005G013082WCore_exact
theorem q11EdgeS005G013082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G013082C q11LiteralS005G013082S = (q11EdgeS005G013082W, q11EdgeS005G013082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G013082C q11LiteralS005G013082S q11EdgeS005G013082X q11EdgeS005G013082Y q11EdgeS005G013082Xp q11EdgeS005G013082Yp q11EdgeS005G013082PE q11EdgeS005G013082FE q11EdgeS005G013082E0 q11EdgeS005G013082E2 q11LiteralS005G013082FS48 q11EdgeS005G013082W q11EdgeS005G013082D
    q11EdgeS005G013082X_exact q11EdgeS005G013082Y_exact q11EdgeS005G013082Xp_exact q11EdgeS005G013082Yp_exact q11EdgeS005G013082PE_exact q11EdgeS005G013082FE_exact q11EdgeS005G013082E0_exact q11EdgeS005G013082E2_exact q11LiteralS005G013082FS48_exact q11EdgeS005G013082WCore_exact q11EdgeS005G013082DCore_exact
def q11EdgeS005G013082TAtanMagnitude : Rat := ((164290337 : Rat) / 125000000)
def q11EdgeS005G013082TAtanReduced : Rat := ((125000000 : Rat) / 164290337)
def q11EdgeS005G013082TAtanRatio : Rat := ((7128989 : Rat) / 1032161348)
def q11EdgeS005G013082TAtanDown : Rat := ((7594167631 : Rat) / 1099511627776)
def q11EdgeS005G013082TAtanUp : Rat := ((474635477 : Rat) / 68719476736)
def q11EdgeS005G013082TAtanIndex : Nat := 3
theorem q11EdgeS005G013082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G013082T = q11EdgeS005G013082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G013082T = N3.frac (164290337) (125000000) := by simp only [q11LiteralS005G013082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (125000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 125000000 ≤ (164290337 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G013082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082TAtanMagnitude = N3.frac (164290337) (125000000) := by simp only [q11EdgeS005G013082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (164290337 : Int) * 125000000 = (164290337 : Int) * 125000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G013082T = q11EdgeS005G013082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G013082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082TAtanMagnitude = q11EdgeS005G013082TAtanReduced := by
  have hBridge1 : q11EdgeS005G013082TAtanMagnitude = N3.frac (164290337) (125000000) := by simp only [q11EdgeS005G013082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G013082TAtanReduced = N3.frac (125000000) (164290337) := by simp only [q11EdgeS005G013082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (125000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 125000000 < (164290337 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G013082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 125000000 * (164290337 : Int) = (125000000 : Int) * 1 * (164290337 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G013082TAtanMagnitude) = N3.frac (125000000) (164290337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G013082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G013082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G013082TAtanMagnitude) = N3.frac (125000000) (164290337) := hBridge14.trans hBridge13
  have hInt16 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125000000 : Int) * 164290337 = (125000000 : Int) * 164290337 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G013082TAtanMagnitude) = q11EdgeS005G013082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G013082TAtanIndex_exact : atIdx q11EdgeS005G013082TAtanReduced = q11EdgeS005G013082TAtanIndex := by
  have hBridge1 : q11EdgeS005G013082TAtanReduced = N3.frac (125000000) (164290337) := by simp only [q11EdgeS005G013082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (164290337 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 164290337 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (164290337 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 164290337 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (164290337 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 164290337 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G013082TAtanIndex]
theorem q11EdgeS005G013082TAtanRatio_exact : (q11EdgeS005G013082TAtanReduced - (q11EdgeS005G013082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082TAtanReduced * ((q11EdgeS005G013082TAtanIndex : Rat) / 4)) = q11EdgeS005G013082TAtanRatio := by
  have hBridge1 : q11EdgeS005G013082TAtanReduced = N3.frac (125000000) (164290337) := by simp only [q11EdgeS005G013082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G013082TAtanRatio = N3.frac (7128989) (1032161348) := by simp only [q11EdgeS005G013082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G013082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G013082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G013082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G013082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (657161348 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((125000000 : Int) * 4 - (3 : Int) * 164290337) * (657161348 : Int) = (7128989 : Int) * 164290337 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G013082TAtanReduced - ((q11EdgeS005G013082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (7128989) (657161348) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125000000 : Int) * (3 : Int) * (164290337 : Int) = (93750000 : Int) * 164290337 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G013082TAtanReduced * ((q11EdgeS005G013082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (93750000) (164290337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 164290337 + (93750000 : Int) * 1) * (164290337 : Int) = (258040337 : Int) * 1 * 164290337 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G013082TAtanReduced * ((q11EdgeS005G013082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (258040337) (164290337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (657161348 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (164290337 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1032161348 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (258040337 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (7128989 : Int) * 164290337 * (1032161348 : Int) = (7128989 : Int) * 657161348 * (258040337 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G013082TAtanReduced - ((q11EdgeS005G013082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082TAtanReduced * ((q11EdgeS005G013082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (7128989) (1032161348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1032161348 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1032161348 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (7128989 : Int) * 1032161348 = (7128989 : Int) * 1032161348 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082TAtanReduced - ((q11EdgeS005G013082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082TAtanReduced * ((q11EdgeS005G013082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082TAtanDown_exact : rdn q11EdgeS005G013082TAtanRatio = q11EdgeS005G013082TAtanDown := by
  have hBridge1 : q11EdgeS005G013082TAtanRatio = N3.frac (7128989) (1032161348) := by simp only [q11EdgeS005G013082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (1032161348 : Nat) := by decide +kernel
  have hInt3 : (7594167631 : Int) * 1032161348 ≤ (7128989 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (7128989 : Int) * 1099511627776 < ((7594167631 : Int)+1) * 1032161348 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G013082TAtanRatio * (1099511627776 : Rat)⌋ = (7594167631 : Int) := N3.floor_mul (7594167631 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G013082TAtanRatio) = N3.frac (7594167631) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7594167631 : Int) * 1099511627776 = (7594167631 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G013082TAtanRatio) = q11EdgeS005G013082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G013082TAtanUp_exact : rup q11EdgeS005G013082TAtanRatio = q11EdgeS005G013082TAtanUp := by
  have hBridge1 : q11EdgeS005G013082TAtanRatio = N3.frac (7128989) (1032161348) := by simp only [q11EdgeS005G013082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G013082TAtanRatio) = N3.frac (-7128989) (1032161348) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (7128989) (1032161348))
  have hInt3 : 0 < (1032161348 : Nat) := by decide +kernel
  have hInt4 : (-7594167632 : Int) * 1032161348 ≤ (-7128989 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-7128989 : Int) * 1099511627776 < ((-7594167632 : Int)+1) * 1032161348 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G013082TAtanRatio) * (1099511627776 : Rat)⌋ = (-7594167632 : Int) := N3.floor_mul (-7594167632 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G013082TAtanRatio) = N3.frac (7594167632) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082TAtanUp = N3.frac (474635477) (68719476736) := by simp only [q11EdgeS005G013082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7594167632 : Int) * 68719476736 = (474635477 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G013082TAtanRatio) = q11EdgeS005G013082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G013082TAtanH0 : Rat := ((8947353552593842248896234596755022761140496186543502787861132158806227987840259129385809208624143598702627922428458811762213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G013082TAtanH1 : Rat := ((2466994414611894566855990939149526997327734805976349277297890446491848726649428486145860220401240507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G013082TAtanH2 : Rat := ((1224383295463876517618392038856036211868251628962664849421346522798470625893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G013082TAtanH3 : Rat := ((144683293832743977883722526642799952113916394491775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G013082TAtanH4 : Rat := ((13297664973322851368398487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G013082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082TAtanP1 : Rat := ((57671382007728152161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G013082TAtanP2 : Rat := ((3325988302681310430922037339823568969921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G013082TAtanP3 : Rat := ((191814341957169221811116718944270842757940706715627520149281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G013082TAtanP4 : Rat := ((11062198189572904251018734435803950489487528382375990756756125608654737002746241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G013082TAtanP5 : Rat := ((637972257636057728754083450458360624769865649323517880812159448098050721267426059845722025318776801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G013082TAtanP6 : Rat := ((36792741780461848930537279019253812540095700053647188633647730674892487075484770475567963351277280659781583648524816961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G013082TAtanH6_exact : hsum (-q11EdgeS005G013082TAtanDown ^ 2) 6 0 = q11EdgeS005G013082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G013082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G013082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G013082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G013082TAtanH5_exact : hsum (-q11EdgeS005G013082TAtanDown ^ 2) 5 1 = q11EdgeS005G013082TAtanH5 := by
  have hBridge1 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (-57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-57671382007728152161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH6)) = q11EdgeS005G013082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G013082TAtanDown ^ 2) 5 0 q11EdgeS005G013082TAtanH6 q11EdgeS005G013082TAtanH5
    q11EdgeS005G013082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_1f75040b18f6d1b3 : q11EdgeS005G013082TAtanH4 = N3.frac (13297664973322851368398487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanH4_exact : hsum (-q11EdgeS005G013082TAtanDown ^ 2) 4 2 = q11EdgeS005G013082TAtanH4 := by
  have hBridge1 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (-57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-57671382007728152161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-57671382007728152161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH5) = N3.frac (-57671382007728152161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-57671382007728152161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297664973322851368398487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH5)) = N3.frac (13297664973322851368398487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082TAtanH4 = N3.frac (13297664973322851368398487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f75040b18f6d1b3
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13297664973322851368398487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297664973322851368398487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH5)) = q11EdgeS005G013082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G013082TAtanDown ^ 2) 4 1 q11EdgeS005G013082TAtanH5 q11EdgeS005G013082TAtanH4
    q11EdgeS005G013082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_1ffcc8206c2d95bc : q11EdgeS005G013082TAtanH3 = N3.frac (144683293832743977883722526642799952113916394491775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanH3_exact : hsum (-q11EdgeS005G013082TAtanDown ^ 2) 3 3 = q11EdgeS005G013082TAtanH3 := by
  have hBridge1 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (-57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082TAtanH4 = N3.frac (13297664973322851368398487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f75040b18f6d1b3
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-57671382007728152161 : Int) * (13297664973322851368398487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-766894716487288348895970873152404574418180407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH4) = N3.frac (-766894716487288348895970873152404574418180407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-766894716487288348895970873152404574418180407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683293832743977883722526642799952113916394491775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH4)) = N3.frac (144683293832743977883722526642799952113916394491775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082TAtanH3 = N3.frac (144683293832743977883722526642799952113916394491775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ffcc8206c2d95bc
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (144683293832743977883722526642799952113916394491775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683293832743977883722526642799952113916394491775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH4)) = q11EdgeS005G013082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G013082TAtanDown ^ 2) 3 2 q11EdgeS005G013082TAtanH4 q11EdgeS005G013082TAtanH3
    q11EdgeS005G013082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_3f705c2563aa504d : q11EdgeS005G013082TAtanH2 = N3.frac (1224383295463876517618392038856036211868251628962664849421346522798470625893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanH2_exact : hsum (-q11EdgeS005G013082TAtanDown ^ 2) 2 4 = q11EdgeS005G013082TAtanH2 := by
  have hBridge1 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (-57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082TAtanH3 = N3.frac (144683293832743977883722526642799952113916394491775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ffcc8206c2d95bc
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-57671382007728152161 : Int) * (144683293832743977883722526642799952113916394491775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-8344085508764556566625831761263920038942314427817711385314939462975775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH3) = N3.frac (-8344085508764556566625831761263920038942314427817711385314939462975775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-8344085508764556566625831761263920038942314427817711385314939462975775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224383295463876517618392038856036211868251628962664849421346522798470625893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH3)) = N3.frac (1224383295463876517618392038856036211868251628962664849421346522798470625893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082TAtanH2 = N3.frac (1224383295463876517618392038856036211868251628962664849421346522798470625893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f705c2563aa504d
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1224383295463876517618392038856036211868251628962664849421346522798470625893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224383295463876517618392038856036211868251628962664849421346522798470625893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH3)) = q11EdgeS005G013082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G013082TAtanDown ^ 2) 2 3 q11EdgeS005G013082TAtanH3 q11EdgeS005G013082TAtanH2
    q11EdgeS005G013082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b536cdcbd9aca20e : q11EdgeS005G013082TAtanH1 = N3.frac (2466994414611894566855990939149526997327734805976349277297890446491848726649428486145860220401240507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanH1_exact : hsum (-q11EdgeS005G013082TAtanDown ^ 2) 1 5 = q11EdgeS005G013082TAtanH1 := by
  have hBridge1 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (-57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082TAtanH2 = N3.frac (1224383295463876517618392038856036211868251628962664849421346522798470625893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f705c2563aa504d
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-57671382007728152161 : Int) * (1224383295463876517618392038856036211868251628962664849421346522798470625893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-70611876756578310259131476305695038388917345584671990942610542815056627211349130660990010504773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH2) = N3.frac (-70611876756578310259131476305695038388917345584671990942610542815056627211349130660990010504773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-70611876756578310259131476305695038388917345584671990942610542815056627211349130660990010504773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466994414611894566855990939149526997327734805976349277297890446491848726649428486145860220401240507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH2)) = N3.frac (2466994414611894566855990939149526997327734805976349277297890446491848726649428486145860220401240507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082TAtanH1 = N3.frac (2466994414611894566855990939149526997327734805976349277297890446491848726649428486145860220401240507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b536cdcbd9aca20e
  have hInt23 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2466994414611894566855990939149526997327734805976349277297890446491848726649428486145860220401240507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466994414611894566855990939149526997327734805976349277297890446491848726649428486145860220401240507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH2)) = q11EdgeS005G013082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G013082TAtanDown ^ 2) 1 4 q11EdgeS005G013082TAtanH2 q11EdgeS005G013082TAtanH1
    q11EdgeS005G013082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_c2c8ffbfe675662f : q11EdgeS005G013082TAtanH0 = N3.frac (8947353552593842248896234596755022761140496186543502787861132158806227987840259129385809208624143598702627922428458811762213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanH0_exact : hsum (-q11EdgeS005G013082TAtanDown ^ 2) 0 6 = q11EdgeS005G013082TAtanH0 := by
  have hBridge1 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (-57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082TAtanH1 = N3.frac (2466994414611894566855990939149526997327734805976349277297890446491848726649428486145860220401240507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b536cdcbd9aca20e
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-57671382007728152161 : Int) * (2466994414611894566855990939149526997327734805976349277297890446491848726649428486145860220401240507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-142274977296014261525334235413383411934385609756684097102511607116022448095610005911940491533987222776568457111252785627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH1) = N3.frac (-142274977296014261525334235413383411934385609756684097102511607116022448095610005911940491533987222776568457111252785627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-142274977296014261525334235413383411934385609756684097102511607116022448095610005911940491533987222776568457111252785627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947353552593842248896234596755022761140496186543502787861132158806227987840259129385809208624143598702627922428458811762213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH1)) = N3.frac (8947353552593842248896234596755022761140496186543502787861132158806227987840259129385809208624143598702627922428458811762213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082TAtanH0 = N3.frac (8947353552593842248896234596755022761140496186543502787861132158806227987840259129385809208624143598702627922428458811762213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2c8ffbfe675662f
  have hInt23 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8947353552593842248896234596755022761140496186543502787861132158806227987840259129385809208624143598702627922428458811762213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947353552593842248896234596755022761140496186543502787861132158806227987840259129385809208624143598702627922428458811762213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G013082TAtanDown ^ 2)) * q11EdgeS005G013082TAtanH1)) = q11EdgeS005G013082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G013082TAtanDown ^ 2) 0 5 q11EdgeS005G013082TAtanH1 q11EdgeS005G013082TAtanH0
    q11EdgeS005G013082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G013082TAtanP0_exact : (q11EdgeS005G013082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G013082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_e07b3f5e6c8eb6bb : q11EdgeS005G013082TAtanP1 = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanP1_exact : (q11EdgeS005G013082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082TAtanP1 := by
  have hBridge1 : q11EdgeS005G013082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge9 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (57671382007728152161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G013082TAtanP0 * (q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G013082TAtanP1 = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e07b3f5e6c8eb6bb
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57671382007728152161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (57671382007728152161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082TAtanP0 * (q11EdgeS005G013082TAtanDown ^ 2)) = q11EdgeS005G013082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082TAtanDown ^ 2) 0 q11EdgeS005G013082TAtanP0 q11EdgeS005G013082TAtanP1 q11EdgeS005G013082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_b4f9319f0682045f : q11EdgeS005G013082TAtanP2 = N3.frac (3325988302681310430922037339823568969921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanP2_exact : (q11EdgeS005G013082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082TAtanP2 := by
  have hBridge1 : q11EdgeS005G013082TAtanP1 = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e07b3f5e6c8eb6bb
  have hBridge2 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge9 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (57671382007728152161 : Int) * (57671382007728152161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3325988302681310430922037339823568969921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G013082TAtanP1 * (q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (3325988302681310430922037339823568969921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G013082TAtanP2 = N3.frac (3325988302681310430922037339823568969921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4f9319f0682045f
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3325988302681310430922037339823568969921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3325988302681310430922037339823568969921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082TAtanP1 * (q11EdgeS005G013082TAtanDown ^ 2)) = q11EdgeS005G013082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082TAtanDown ^ 2) 1 q11EdgeS005G013082TAtanP1 q11EdgeS005G013082TAtanP2 q11EdgeS005G013082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_caaa538b6507d683 : q11EdgeS005G013082TAtanP3 = N3.frac (191814341957169221811116718944270842757940706715627520149281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanP3_exact : (q11EdgeS005G013082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082TAtanP3 := by
  have hBridge1 : q11EdgeS005G013082TAtanP2 = N3.frac (3325988302681310430922037339823568969921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4f9319f0682045f
  have hBridge2 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge9 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3325988302681310430922037339823568969921 : Int) * (57671382007728152161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (191814341957169221811116718944270842757940706715627520149281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G013082TAtanP2 * (q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (191814341957169221811116718944270842757940706715627520149281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G013082TAtanP3 = N3.frac (191814341957169221811116718944270842757940706715627520149281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_caaa538b6507d683
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191814341957169221811116718944270842757940706715627520149281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (191814341957169221811116718944270842757940706715627520149281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082TAtanP2 * (q11EdgeS005G013082TAtanDown ^ 2)) = q11EdgeS005G013082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082TAtanDown ^ 2) 2 q11EdgeS005G013082TAtanP2 q11EdgeS005G013082TAtanP3 q11EdgeS005G013082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed2a129c6b7d1aa0 : q11EdgeS005G013082TAtanP4 = N3.frac (11062198189572904251018734435803950489487528382375990756756125608654737002746241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanP4_exact : (q11EdgeS005G013082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082TAtanP4 := by
  have hBridge1 : q11EdgeS005G013082TAtanP3 = N3.frac (191814341957169221811116718944270842757940706715627520149281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_caaa538b6507d683
  have hBridge2 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge9 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (191814341957169221811116718944270842757940706715627520149281 : Int) * (57671382007728152161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11062198189572904251018734435803950489487528382375990756756125608654737002746241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G013082TAtanP3 * (q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (11062198189572904251018734435803950489487528382375990756756125608654737002746241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G013082TAtanP4 = N3.frac (11062198189572904251018734435803950489487528382375990756756125608654737002746241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed2a129c6b7d1aa0
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11062198189572904251018734435803950489487528382375990756756125608654737002746241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11062198189572904251018734435803950489487528382375990756756125608654737002746241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082TAtanP3 * (q11EdgeS005G013082TAtanDown ^ 2)) = q11EdgeS005G013082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082TAtanDown ^ 2) 3 q11EdgeS005G013082TAtanP3 q11EdgeS005G013082TAtanP4 q11EdgeS005G013082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_61dfb824ac7aa754 : q11EdgeS005G013082TAtanP5 = N3.frac (637972257636057728754083450458360624769865649323517880812159448098050721267426059845722025318776801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanP5_exact : (q11EdgeS005G013082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082TAtanP5 := by
  have hBridge1 : q11EdgeS005G013082TAtanP4 = N3.frac (11062198189572904251018734435803950489487528382375990756756125608654737002746241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed2a129c6b7d1aa0
  have hBridge2 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge9 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (11062198189572904251018734435803950489487528382375990756756125608654737002746241 : Int) * (57671382007728152161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (637972257636057728754083450458360624769865649323517880812159448098050721267426059845722025318776801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G013082TAtanP4 * (q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (637972257636057728754083450458360624769865649323517880812159448098050721267426059845722025318776801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G013082TAtanP5 = N3.frac (637972257636057728754083450458360624769865649323517880812159448098050721267426059845722025318776801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61dfb824ac7aa754
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (637972257636057728754083450458360624769865649323517880812159448098050721267426059845722025318776801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (637972257636057728754083450458360624769865649323517880812159448098050721267426059845722025318776801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082TAtanP4 * (q11EdgeS005G013082TAtanDown ^ 2)) = q11EdgeS005G013082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082TAtanDown ^ 2) 4 q11EdgeS005G013082TAtanP4 q11EdgeS005G013082TAtanP5 q11EdgeS005G013082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_a0d225bb08fca37f : q11EdgeS005G013082TAtanP6 = N3.frac (36792741780461848930537279019253812540095700053647188633647730674892487075484770475567963351277280659781583648524816961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanP6_exact : (q11EdgeS005G013082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082TAtanP6 := by
  have hBridge1 : q11EdgeS005G013082TAtanP5 = N3.frac (637972257636057728754083450458360624769865649323517880812159448098050721267426059845722025318776801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61dfb824ac7aa754
  have hBridge2 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (7594167631 : Int) * (7594167631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (57671382007728152161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G013082TAtanDown ^ 2) = (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanDown) := pow_two q11EdgeS005G013082TAtanDown
  have hBridge9 : (q11EdgeS005G013082TAtanDown ^ 2) = N3.frac (57671382007728152161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (637972257636057728754083450458360624769865649323517880812159448098050721267426059845722025318776801 : Int) * (57671382007728152161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (36792741780461848930537279019253812540095700053647188633647730674892487075484770475567963351277280659781583648524816961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G013082TAtanP5 * (q11EdgeS005G013082TAtanDown ^ 2)) = N3.frac (36792741780461848930537279019253812540095700053647188633647730674892487075484770475567963351277280659781583648524816961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G013082TAtanP6 = N3.frac (36792741780461848930537279019253812540095700053647188633647730674892487075484770475567963351277280659781583648524816961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a0d225bb08fca37f
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36792741780461848930537279019253812540095700053647188633647730674892487075484770475567963351277280659781583648524816961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (36792741780461848930537279019253812540095700053647188633647730674892487075484770475567963351277280659781583648524816961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082TAtanP5 * (q11EdgeS005G013082TAtanDown ^ 2)) = q11EdgeS005G013082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082TAtanDown ^ 2) 5 q11EdgeS005G013082TAtanP5 q11EdgeS005G013082TAtanP6 q11EdgeS005G013082TAtanP5_exact hBridge19
def q11EdgeS005G013082TAtanSeries : QI := ⟨((1067868518814259060058965160054637741406604194805066819359066076396644214321498707416283106408930248949557915425228425717124597152383076511872202523566748192249 : Rat) / (45045 * 2 ^ 520)), ((1067868518954878223507949032053534812009165413001890753039560513616877958646392210262904535040018403955417733488750165935937315015762819266019841182590695649799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G013082TAtanShifted : QI := ⟨((9590256000780927695278588512585386212623035532788386365191871227519185406155589127969535041596319102572876682495494898672170584548058936188441557941912769058927985204492669609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9590256000794338183750916343596127325132595267032173616894794553417137613759804779110332449221437535899577862721851343072317915217146762953434149669526939664379444951061982551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G013082TAtanPositive : QI := ⟨((13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G013082TAtanValue : QI := ⟨((1011977827697 : Rat) / 1099511627776), ((1011977827699 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ce52517a1d6dd2ca : q11EdgeS005G013082TAtanSeries.lo = N3.frac (1067868518814259060058965160054637741406604194805066819359066076396644214321498707416283106408930248949557915425228425717124597152383076511872202523566748192249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_233152431c02bbce : q11EdgeS005G013082TAtanSeries.hi = N3.frac (1067868518954878223507949032053534812009165413001890753039560513616877958646392210262904535040018403955417733488750165935937315015762819266019841182590695649799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G013082TAtanSeries_exact : atser q11EdgeS005G013082TAtanRatio = q11EdgeS005G013082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G013082TAtanRatio q11EdgeS005G013082TAtanDown q11EdgeS005G013082TAtanUp q11EdgeS005G013082TAtanH0 q11EdgeS005G013082TAtanP6 q11EdgeS005G013082TAtanSeries
    q11EdgeS005G013082TAtanDown_exact q11EdgeS005G013082TAtanUp_exact q11EdgeS005G013082TAtanH0_exact q11EdgeS005G013082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G013082TAtanSeries.lo = N3.frac (1067868518814259060058965160054637741406604194805066819359066076396644214321498707416283106408930248949557915425228425717124597152383076511872202523566748192249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce52517a1d6dd2ca
      have hBridge3 : q11EdgeS005G013082TAtanSeries.hi = N3.frac (1067868518954878223507949032053534812009165413001890753039560513616877958646392210262904535040018403955417733488750165935937315015762819266019841182590695649799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_233152431c02bbce
      have hBridge4 : q11EdgeS005G013082TAtanDown = N3.frac (7594167631) (1099511627776) := by simp only [q11EdgeS005G013082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G013082TAtanUp = N3.frac (474635477) (68719476736) := by simp only [q11EdgeS005G013082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G013082TAtanH0 = N3.frac (8947353552593842248896234596755022761140496186543502787861132158806227987840259129385809208624143598702627922428458811762213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2c8ffbfe675662f
      have hBridge7 : q11EdgeS005G013082TAtanP6 = N3.frac (36792741780461848930537279019253812540095700053647188633647730674892487075484770475567963351277280659781583648524816961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a0d225bb08fca37f
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (7594167631 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (7594167631 : Int) * (8947353552593842248896234596755022761140496186543502787861132158806227987840259129385809208624143598702627922428458811762213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (67947702732221012896488030252459331489321400783127606644933269563419408186462757479033953202875197362363350563142980821501320033527403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanH0) = N3.frac (67947702732221012896488030252459331489321400783127606644933269563419408186462757479033953202875197362363350563142980821501320033527403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (7594167631 : Int) * (36792741780461848930537279019253812540095700053647188633647730674892487075484770475567963351277280659781583648524816961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (279410248684924681378698171766832728965336654989692443415798713747874309753732297579022703622864207292215626073546045865425989391 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanP6) = N3.frac (279410248684924681378698171766832728965336654989692443415798713747874309753732297579022703622864207292215626073546045865425989391) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (279410248684924681378698171766832728965336654989692443415798713747874309753732297579022703622864207292215626073546045865425989391 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (279410248684924681378698171766832728965336654989692443415798713747874309753732297579022703622864207292215626073546045865425989391 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (279410248684924681378698171766832728965336654989692443415798713747874309753732297579022703622864207292215626073546045865425989391) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((67947702732221012896488030252459331489321400783127606644933269563419408186462757479033953202875197362363350563142980821501320033527403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (279410248684924681378698171766832728965336654989692443415798713747874309753732297579022703622864207292215626073546045865425989391 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1067868518814259060058965160054637741406604194805066819359066076396644214321498707416283106408930248949557915425228425717124597152383076511872202523566748192249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanH0) - ((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1067868518814259060058965160054637741406604194805066819359066076396644214321498707416283106408930248949557915425228425717124597152383076511872202523566748192249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((67947702732221012896488030252459331489321400783127606644933269563419408186462757479033953202875197362363350563142980821501320033527403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (279410248684924681378698171766832728965336654989692443415798713747874309753732297579022703622864207292215626073546045865425989391 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1067868518814259060058965161990950764793132236759445149703216888126427233400067340287768192681699215542922737647855761823573553687437365201546300370968854671879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanH0) + ((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1067868518814259060058965161990950764793132236759445149703216888126427233400067340287768192681699215542922737647855761823573553687437365201546300370968854671879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((474635477 : Int) * 1099511627776 - (7594167631 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G013082TAtanUp - q11EdgeS005G013082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((1067868518814259060058965161990950764793132236759445149703216888126427233400067340287768192681699215542922737647855761823573553687437365201546300370968854671879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1067868518954878223507949032053534812009165413001890753039560513616877958646392210262904535040018403955417733488750165935937315015762819266019841182590695649799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanH0) + ((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G013082TAtanUp - q11EdgeS005G013082TAtanDown)) = N3.frac (1067868518954878223507949032053534812009165413001890753039560513616877958646392210262904535040018403955417733488750165935937315015762819266019841182590695649799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (1067868518814259060058965160054637741406604194805066819359066076396644214321498707416283106408930248949557915425228425717124597152383076511872202523566748192249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1067868518814259060058965160054637741406604194805066819359066076396644214321498707416283106408930248949557915425228425717124597152383076511872202523566748192249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanH0) - ((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G013082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (1067868518954878223507949032053534812009165413001890753039560513616877958646392210262904535040018403955417733488750165935937315015762819266019841182590695649799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1067868518954878223507949032053534812009165413001890753039560513616877958646392210262904535040018403955417733488750165935937315015762819266019841182590695649799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanH0) + ((q11EdgeS005G013082TAtanDown * q11EdgeS005G013082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G013082TAtanUp - q11EdgeS005G013082TAtanDown)) = q11EdgeS005G013082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_b1700d6670e4d874 : q11EdgeS005G013082TAtanShifted.lo = N3.frac (9590256000780927695278588512585386212623035532788386365191871227519185406155589127969535041596319102572876682495494898672170584548058936188441557941912769058927985204492669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_64821bbf25023ae3 : q11EdgeS005G013082TAtanShifted.hi = N3.frac (9590256000794338183750916343596127325132595267032173616894794553417137613759804779110332449221437535899577862721851343072317915217146762953434149669526939664379444951061982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G013082TAtanShifted_exact : atanS q11EdgeS005G013082TAtanReduced = q11EdgeS005G013082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G013082TAtanReduced q11EdgeS005G013082TAtanRatio q11EdgeS005G013082TAtanIndex q11EdgeS005G013082TAtanSeries q11EdgeS005G013082TAtanShifted
    q11EdgeS005G013082TAtanIndex_exact q11EdgeS005G013082TAtanRatio_exact q11EdgeS005G013082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G013082TAtanShifted.lo = N3.frac (9590256000780927695278588512585386212623035532788386365191871227519185406155589127969535041596319102572876682495494898672170584548058936188441557941912769058927985204492669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1700d6670e4d874
      have hBridge3 : q11EdgeS005G013082TAtanShifted.hi = N3.frac (9590256000794338183750916343596127325132595267032173616894794553417137613759804779110332449221437535899577862721851343072317915217146762953434149669526939664379444951061982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64821bbf25023ae3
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
      have hBridge22 : q11EdgeS005G013082TAtanSeries.lo = N3.frac (1067868518814259060058965160054637741406604194805066819359066076396644214321498707416283106408930248949557915425228425717124597152383076511872202523566748192249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce52517a1d6dd2ca
      have hBridge23 : q11EdgeS005G013082TAtanSeries.hi = N3.frac (1067868518954878223507949032053534812009165413001890753039560513616877958646392210262904535040018403955417733488750165935937315015762819266019841182590695649799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_233152431c02bbce
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1067868518814259060058965160054637741406604194805066819359066076396644214321498707416283106408930248949557915425228425717124597152383076511872202523566748192249 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9590256000780927695278588512585386212623035532788386365191871227519185406155589127969535041596319102572876682495494898672170584548058936188441557941912769058927985204492669609 : Int) * 500000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G013082TAtanSeries.lo) = N3.frac (9590256000780927695278588512585386212623035532788386365191871227519185406155589127969535041596319102572876682495494898672170584548058936188441557941912769058927985204492669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1067868518954878223507949032053534812009165413001890753039560513616877958646392210262904535040018403955417733488750165935937315015762819266019841182590695649799 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9590256000794338183750916343596127325132595267032173616894794553417137613759804779110332449221437535899577862721851343072317915217146762953434149669526939664379444951061982551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G013082TAtanSeries.hi) = N3.frac (9590256000794338183750916343596127325132595267032173616894794553417137613759804779110332449221437535899577862721851343072317915217146762953434149669526939664379444951061982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (9590256000780927695278588512585386212623035532788386365191871227519185406155589127969535041596319102572876682495494898672170584548058936188441557941912769058927985204492669609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9590256000780927695278588512585386212623035532788386365191871227519185406155589127969535041596319102572876682495494898672170584548058936188441557941912769058927985204492669609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G013082TAtanSeries.lo) = q11EdgeS005G013082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (9590256000794338183750916343596127325132595267032173616894794553417137613759804779110332449221437535899577862721851343072317915217146762953434149669526939664379444951061982551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9590256000794338183750916343596127325132595267032173616894794553417137613759804779110332449221437535899577862721851343072317915217146762953434149669526939664379444951061982551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G013082TAtanSeries.hi) = q11EdgeS005G013082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G013082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_88a48f65dbb48944 : q11EdgeS005G013082TAtanPositive.lo = N3.frac (13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ec5c9cf641dce53 : q11EdgeS005G013082TAtanPositive.hi = N3.frac (13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082TAtanPositive_exact : atanP q11EdgeS005G013082TAtanMagnitude = q11EdgeS005G013082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082TAtanMagnitude q11EdgeS005G013082TAtanReduced q11EdgeS005G013082TAtanShifted q11EdgeS005G013082TAtanPositive q11EdgeS005G013082TAtanReduced_exact q11EdgeS005G013082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G013082TAtanMagnitude = N3.frac (164290337) (125000000) := by simp only [q11EdgeS005G013082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082TAtanShifted.lo = N3.frac (9590256000780927695278588512585386212623035532788386365191871227519185406155589127969535041596319102572876682495494898672170584548058936188441557941912769058927985204492669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1700d6670e4d874
  have hBridge3 : q11EdgeS005G013082TAtanShifted.hi = N3.frac (9590256000794338183750916343596127325132595267032173616894794553417137613759804779110332449221437535899577862721851343072317915217146762953434149669526939664379444951061982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64821bbf25023ae3
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (125000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 125000000 < (164290337 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G013082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9590256000794338183750916343596127325132595267032173616894794553417137613759804779110332449221437535899577862721851343072317915217146762953434149669526939664379444951061982551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082TAtanShifted.hi) = N3.frac (13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9590256000780927695278588512585386212623035532788386365191871227519185406155589127969535041596319102572876682495494898672170584548058936188441557941912769058927985204492669609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082TAtanShifted.lo) = N3.frac (13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G013082TAtanPositive.lo = N3.frac (13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a48f65dbb48944
  have hBridge46 : q11EdgeS005G013082TAtanPositive.hi = N3.frac (13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ec5c9cf641dce53
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082TAtanShifted.hi) = q11EdgeS005G013082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082TAtanShifted.lo) = q11EdgeS005G013082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G013082TAtanValue_exact : atanI q11LiteralS005G013082T = q11EdgeS005G013082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G013082T q11EdgeS005G013082TAtanMagnitude q11EdgeS005G013082TAtanPositive q11EdgeS005G013082TAtanValue q11EdgeS005G013082TAtanMagnitude_exact q11EdgeS005G013082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G013082T = N3.frac (164290337) (125000000) := by simp only [q11LiteralS005G013082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082TAtanPositive.lo = N3.frac (13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a48f65dbb48944
  have hBridge3 : q11EdgeS005G013082TAtanPositive.hi = N3.frac (13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ec5c9cf641dce53
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (125000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 125000000 ≤ (164290337 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G013082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (1011977827697 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6356638300575516079593179015991169361169153941778236293496438324861337503878929037566942939888737474872652354661761347443581323884191237882028217764153732943018649228970819584 rfl
  have hInt11 : (13571116977666158746222052284269271131796837546899752940992987773255479540424896873498273498478449815587098963276001751337911300242585332453669622309088004479105474781084029609 : Int) * 1099511627776 < ((1011977827697 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8388349692692654973881233973368751019990710154622749050731047642727697182025927494904747190993297801013516713990832992417437808226749515126690134762190459056981350771029180415 rfl
  have hBridge12 : (rdn q11EdgeS005G013082TAtanPositive.lo) = N3.frac (1011977827697) 1099511627776 := root129_rdn_cert (1011977827697 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((1011977827699 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6356638397849230782725490407622711570987800513410107662610054900445552470848071054169084268239318756227907070130073413567425291586521765671254888318470932777612876039151681535 rfl
  have hInt15 : (13571116977679569234768105055246353099573769346090339794601710419635436674750249954477016079533092531576158594156768372117489476254936130917967309697256878849600526290285063511 : Int) * 1099511627776 ≤ (1011977827699 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8388349595418940270748922581737208810172063582990877681617431067143482215056785478302605862642716519658261998522520926293593840524418987337463464207873259222387123960848318464 rfl
  have hBridge16 : (rup q11EdgeS005G013082TAtanPositive.hi) = N3.frac (1011977827699) 1099511627776 := root129_rup_cert (1011977827699 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G013082TAtanValue.lo = N3.frac (1011977827697) (1099511627776) := by simp only [q11EdgeS005G013082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G013082TAtanValue.hi = N3.frac (1011977827699) (1099511627776) := by simp only [q11EdgeS005G013082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1011977827697 : Int) * 1099511627776 = (1011977827697 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G013082TAtanPositive.lo) = q11EdgeS005G013082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1011977827699 : Int) * 1099511627776 = (1011977827699 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G013082TAtanPositive.hi) = q11EdgeS005G013082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G013082T : QI := ⟨((1011977827697 : Rat) / 549755813888), ((1011977827699 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082T_exact : smul 2 (atanI q11LiteralS005G013082T) = q11EdgeS005G013082T := by
  exact q11TFromAtan082_exact q11LiteralS005G013082T q11EdgeS005G013082TAtanValue q11EdgeS005G013082T q11EdgeS005G013082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G013082TAtanValue.lo = N3.frac (1011977827697) (1099511627776) := by simp only [q11EdgeS005G013082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G013082TAtanValue.hi = N3.frac (1011977827699) (1099511627776) := by simp only [q11EdgeS005G013082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G013082T.lo = N3.frac (1011977827697) (549755813888) := by simp only [q11EdgeS005G013082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G013082T.hi = N3.frac (1011977827699) (549755813888) := by simp only [q11EdgeS005G013082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1011977827697 : Int) * (549755813888 : Int) = (1011977827697 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G013082TAtanValue.lo) = N3.frac (1011977827697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1011977827697 : Int) * 549755813888 = (1011977827697 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G013082TAtanValue.lo) = q11EdgeS005G013082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1011977827699 : Int) * (549755813888 : Int) = (1011977827699 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G013082TAtanValue.hi) = N3.frac (1011977827699) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1011977827699 : Int) * 549755813888 = (1011977827699 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G013082TAtanValue.hi) = q11EdgeS005G013082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
