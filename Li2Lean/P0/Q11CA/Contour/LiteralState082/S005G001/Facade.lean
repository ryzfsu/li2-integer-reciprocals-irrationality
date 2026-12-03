/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.Edges08_08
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

def q11EdgeS005G001082PE : List EV := [q11EdgeS005G001082P00, q11EdgeS005G001082P01, q11EdgeS005G001082P02, q11EdgeS005G001082P03, q11EdgeS005G001082P04, q11EdgeS005G001082P05, q11EdgeS005G001082P06, q11EdgeS005G001082P07, q11EdgeS005G001082P08]
def q11EdgeS005G001082FE : List EV := [q11EdgeS005G001082F00, q11EdgeS005G001082F01, q11EdgeS005G001082F02, q11EdgeS005G001082F03, q11EdgeS005G001082F04]
theorem q11EdgeS005G001082PE_exact : q11PEdges q11EdgeS005G001082X q11EdgeS005G001082Y = q11EdgeS005G001082PE := by
  change [edge (q11EdgeS005G001082X - pinnedEdge 0) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X - pinnedEdge 1) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X - pinnedEdge 2) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X - pinnedEdge 3) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X - pinnedEdge 4) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X - pinnedEdge 5) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X - pinnedEdge 6) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X - pinnedEdge 7) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X - pinnedEdge 8) q11EdgeS005G001082Y] = q11EdgeS005G001082PE
  rw [q11EdgeS005G001082P00_exact, q11EdgeS005G001082P01_exact, q11EdgeS005G001082P02_exact, q11EdgeS005G001082P03_exact, q11EdgeS005G001082P04_exact, q11EdgeS005G001082P05_exact, q11EdgeS005G001082P06_exact, q11EdgeS005G001082P07_exact, q11EdgeS005G001082P08_exact]
  rfl
theorem q11EdgeS005G001082FE_exact : q11FEdges q11EdgeS005G001082X q11EdgeS005G001082Y = q11EdgeS005G001082FE := by
  change [edge (q11EdgeS005G001082X + frequencyEdge 0) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X + frequencyEdge 1) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X + frequencyEdge 2) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X + frequencyEdge 3) q11EdgeS005G001082Y, edge (q11EdgeS005G001082X + frequencyEdge 4) q11EdgeS005G001082Y] = q11EdgeS005G001082FE
  rw [q11EdgeS005G001082F00_exact, q11EdgeS005G001082F01_exact, q11EdgeS005G001082F02_exact, q11EdgeS005G001082F03_exact, q11EdgeS005G001082F04_exact]
  rfl
def q11EdgeS005G001082W : QI := ⟨((-8588217168233700177534752088108115304067450213146021 : Rat) / 1532537035535798699179376640000000000000000000000000), ((-4294108580351783813488361363588882206505462876762737 : Rat) / 766268517767899349589688320000000000000000000000000)⟩
def q11EdgeS005G001082D : QI := ⟨((5338379376224514423928859102018536120578385327 : Rat) / 2092423899184877157279575572480000000000000000), ((5338379397882217518591236323744267607958286383 : Rat) / 2092423899184877157279575572480000000000000000)⟩
theorem q11EdgeS005G001082WCore_exact : q11WIcore q11EdgeS005G001082X q11EdgeS005G001082PE q11EdgeS005G001082FE q11EdgeS005G001082E0 q11EdgeS005G001082E2 q11LiteralS005G001082FS48 = q11EdgeS005G001082W := by
  exact q11WICore082_exact q11EdgeS005G001082X q11EdgeS005G001082PE q11EdgeS005G001082FE q11EdgeS005G001082E0 q11EdgeS005G001082E2 q11LiteralS005G001082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G001082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G001082X = (Li2Lean.P0.Q11Data.N3.frac (11639648491136844135241) (7612193800686790045000)) := by unfold q11EdgeS005G001082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G001082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (357751439559) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (178875719967) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G001082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (290471145221) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (290471145227) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G001082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (115535239061) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (231070478127) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G001082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11221787533) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (44887150133) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G001082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (135781271227) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (135781271231) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G001082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12434704847) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (24869409695) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G001082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17533086275) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (17533086285) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G001082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5872472765) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (46979782695) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G001082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7240605641) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (3620302821) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G001082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (918884780135) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (918884780175) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G001082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2028141218909) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1014070609467) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G001082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (865432212435) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (3461728849747) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G001082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5151476044989) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (643934505625) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G001082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7051182360403) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (7051182360413) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G001082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (515543757005) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (257771878505) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G001082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-58647040537) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-58647040377) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G001082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-32575388073) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-16287693995) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G001082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((357751439559 : Int) * (137438953472) - (3620302821) * (1099511627776)) * (1099511627776) = (328789016991) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (357751439559) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3620302821) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (328789016991) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((178875719967 : Int) * (274877906944) - (7240605641) * (549755813888)) * (549755813888) = (164394508685) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (178875719967) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (7240605641) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (164394508685) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (328789016991) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (164394508685) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((515543757005 : Int) * (1099511627776) - (-58647040377) * (1099511627776)) * (549755813888) = (287095398691) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (515543757005) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-58647040377) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (287095398691) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((257771878505 : Int) * (1099511627776) - (-58647040537) * (549755813888)) * (1099511627776) = (574190797547) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (257771878505) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-58647040537) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (574190797547) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082E0.g q11EdgeS005G001082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (287095398691) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (574190797547) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((328789016991 : Int) * (549755813888) + (287095398691) * (1099511627776)) * (1099511627776) = (902979814373) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (328789016991) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (287095398691) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (902979814373) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((164394508685 : Int) * (1099511627776) + (574190797547) * (549755813888)) * (1099511627776) = (902979814917) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (164394508685) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (574190797547) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (902979814917) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082E0.g q11EdgeS005G001082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (902979814373) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (902979814917) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (3990981863374475779112960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((11639648491136844135241 : Int) * (1257187716482548928405104471)) * (3990981863374475779112960000000000000000000000000) = (14633223107231875228241803182947571003664257762511) * (7612193800686790045000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (11639648491136844135241) (7612193800686790045000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14633223107231875228241803182947571003664257762511) (3990981863374475779112960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (498872732921809472389120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((11639648491136844135241 : Int) * (157148464642155793327314923)) * (498872732921809472389120000000000000000000000000) = (1829152889356540380537595686630605921702409501443) * (7612193800686790045000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (11639648491136844135241) (7612193800686790045000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1829152889356540380537595686630605921702409501443) (498872732921809472389120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (7612193800686790045000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (7612193800686790045000) ≤ (11639648491136844135241) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (11639648491136844135241) (7612193800686790045000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G001082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14633223107231875228241803182947571003664257762511) (3990981863374475779112960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1829152889356540380537595686630605921702409501443) (498872732921809472389120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0110 : ((918884780135 : Int) * (549755813888) - (257771878505) * (1099511627776)) * (1099511627776) = (403341023125) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (918884780135) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (257771878505) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (403341023125) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((918884780175 : Int) * (1099511627776) - (515543757005) * (1099511627776)) * (549755813888) = (201670511585) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (918884780175) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (515543757005) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (201670511585) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F00.g q11EdgeS005G001082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (403341023125) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (201670511585) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (3990981863374475779112960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (3990981863374475779112960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((14633223107231875228241803182947571003664257762511 : Int) * (1099511627776) + (403341023125) * (3990981863374475779112960000000000000000000000000)) * (3990981863374475779112960000000000000000000000000) = (16097261019502798949756678971934253895509960887511) * (3990981863374475779112960000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (14633223107231875228241803182947571003664257762511) (3990981863374475779112960000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (403341023125) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (16097261019502798949756678971934253895509960887511) (3990981863374475779112960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (498872732921809472389120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (498872732921809472389120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1829152889356540380537595686630605921702409501443 : Int) * (549755813888) + (201670511585) * (498872732921809472389120000000000000000000000000)) * (498872732921809472389120000000000000000000000000) = (2012157628410823340562266665573119387583757157693) * (498872732921809472389120000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1829152889356540380537595686630605921702409501443) (498872732921809472389120000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (201670511585) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (2012157628410823340562266665573119387583757157693) (498872732921809472389120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G001082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F00.g q11EdgeS005G001082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16097261019502798949756678971934253895509960887511) (3990981863374475779112960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2012157628410823340562266665573119387583757157693) (498872732921809472389120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (3990981863374475779112960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (3990981863374475779112960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((16097261019502798949756678971934253895509960887511 : Int) * (2000000000000000000000) + (1693147180559945309417) * (3990981863374475779112960000000000000000000000000)) * (3990981863374475779112960000000000000000000000000) = (19475920864321984211630812564598443162007333047511) * (3990981863374475779112960000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (16097261019502798949756678971934253895509960887511) (3990981863374475779112960000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19475920864321984211630812564598443162007333047511) (3990981863374475779112960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (498872732921809472389120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (498872732921809472389120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((2012157628410823340562266665573119387583757157693 : Int) * (1000000000000000000000) + (846573590279972654709) * (498872732921809472389120000000000000000000000000)) * (498872732921809472389120000000000000000000000000) = (2434490109013221498296782801022603950632123237693) * (498872732921809472389120000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (2012157628410823340562266665573119387583757157693) (498872732921809472389120000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2434490109013221498296782801022603950632123237693) (498872732921809472389120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G001082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F00.g q11EdgeS005G001082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19475920864321984211630812564598443162007333047511) (3990981863374475779112960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2434490109013221498296782801022603950632123237693) (498872732921809472389120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0168 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((357751439559 : Int) * (1099511627776) - (290471145227) * (1099511627776)) * (274877906944) = (16820073583) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (357751439559) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (290471145227) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (16820073583) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((178875719967 : Int) * (1099511627776) - (290471145221) * (549755813888)) * (1099511627776) = (67280294713) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (178875719967) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (290471145221) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (67280294713) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16820073583) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (67280294713) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (16820073583)) * (25769803776000000000000) = (117740515081) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (16820073583) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (117740515081) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (67280294713)) * (103079215104000000000000) = (470962062991) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (67280294713) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (470962062991) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (117740515081) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (470962062991) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0220 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((290471145221 : Int) * (1099511627776) - (231070478127) * (1099511627776)) * (549755813888) = (29700333547) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (290471145221) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (231070478127) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (29700333547) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((290471145227 : Int) * (549755813888) - (115535239061) * (1099511627776)) * (1099511627776) = (59400667105) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (290471145227) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (115535239061) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (59400667105) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (29700333547) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (59400667105) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (29700333547)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (29700333547) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (59400667105)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (59400667105) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((115535239061 : Int) * (274877906944) - (44887150133) * (549755813888)) * (549755813888) = (25760938795) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (115535239061) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (44887150133) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (25760938795) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((231070478127 : Int) * (68719476736) - (11221787533) * (1099511627776)) * (1099511627776) = (51521877599) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (231070478127) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (11221787533) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (51521877599) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25760938795) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (51521877599) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (25760938795)) * (1649267441664000000000) = (22196172301177957027) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (25760938795) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (22196172301177957027) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (51521877599)) * (16492674416640000000000) = (221961723050552526547) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (51521877599) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (221961723050552526547) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22196172301177957027) (1649267441664000000000)), (Li2Lean.P0.Q11Data.N3.frac (221961723050552526547) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((11221787533 : Int) * (1099511627776) - (135781271231) * (68719476736)) * (1099511627776) = (43767329297) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (11221787533) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (135781271231) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (43767329297) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((44887150133 : Int) * (1099511627776) - (135781271227) * (274877906944)) * (1099511627776) = (43767329305) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (44887150133) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (135781271227) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (43767329305) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (43767329297) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (43767329305) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (43767329297)) * (412316860416000000000000) = (9057173245366925996113) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (43767329297) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9057173245366925996113) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (43767329305)) * (82463372083200000000000) = (1811434649404487814469) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (43767329305) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1811434649404487814469) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9057173245366925996113) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1811434649404487814469) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((135781271227 : Int) * (274877906944) - (24869409695) * (1099511627776)) * (1099511627776) = (36303632447) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (135781271227) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (24869409695) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (36303632447) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((135781271231 : Int) * (137438953472) - (12434704847) * (1099511627776)) * (1099511627776) = (36303632455) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (135781271231) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (12434704847) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (36303632455) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (36303632447) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (36303632455) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (36303632447)) * (8246337208320000000000) = (189399094063632459139) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (36303632447) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (189399094063632459139) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (36303632455)) * (1649267441664000000000) = (37879818821073825967) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (36303632455) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (37879818821073825967) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (189399094063632459139) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (37879818821073825967) (1649267441664000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((12434704847 : Int) * (274877906944) - (17533086285) * (137438953472)) * (274877906944) = (7336323409) * (137438953472) * (274877906944) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (12434704847) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (17533086285) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (7336323409) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((24869409695 : Int) * (274877906944) - (17533086275) * (274877906944)) * (68719476736) = (1834080855) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (24869409695) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (17533086275) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1834080855) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7336323409) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1834080855) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (7336323409)) * (25769803776000000000000) = (589948257269623439179) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (7336323409) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (589948257269623439179) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (429496729600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (1834080855)) * (429496729600000000000) = (9832470969236419267) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1834080855) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (9832470969236419267) (429496729600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (589948257269623439179) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9832470969236419267) (429496729600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((17533086275 : Int) * (1099511627776) - (46979782695) * (274877906944)) * (1099511627776) = (23152562405) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (17533086275) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (46979782695) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (23152562405) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((17533086285 : Int) * (137438953472) - (5872472765) * (274877906944)) * (274877906944) = (5788140755) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (17533086285) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (5872472765) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (5788140755) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23152562405) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5788140755) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (23152562405)) * (20615843020800000000000) = (434110545089119487519) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (23152562405) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (434110545089119487519) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (5788140755)) * (5153960755200000000000) = (108527639155092371849) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5788140755) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (108527639155092371849) (5153960755200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (434110545089119487519) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (108527639155092371849) (5153960755200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((5872472765 : Int) * (137438953472) - (3620302821) * (137438953472)) * (17179869184) = (281521243) * (137438953472) * (137438953472) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (5872472765) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (3620302821) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (281521243) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((46979782695 : Int) * (274877906944) - (7240605641) * (1099511627776)) * (1099511627776) = (18017360131) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (46979782695) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (7240605641) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (18017360131) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P07.g q11EdgeS005G001082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (281521243) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (18017360131) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (281521243)) * (1610612736000000000000) = (26392616530968478757) * (93750000000) * (17179869184) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (281521243) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (26392616530968478757) (1610612736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (18017360131)) * (103079215104000000000000) = (1689127512263232639869) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18017360131) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1689127512263232639869) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P07.g q11EdgeS005G001082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26392616530968478757) (1610612736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1689127512263232639869) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0577 : ((2028141218909 : Int) * (1099511627776) - (918884780175) * (1099511627776)) * (549755813888) = (554628219367) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (2028141218909) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (918884780175) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (554628219367) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((1014070609467 : Int) * (1099511627776) - (918884780135) * (549755813888)) * (1099511627776) = (1109256438799) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (1014070609467) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (918884780135) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1109256438799) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (554628219367) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1109256438799) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (554628219367)) * (103079215104000000000000) = (80925326946281235899297) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (554628219367) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (80925326946281235899297) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (1109256438799)) * (206158430208000000000000) = (161850653902046565950009) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1109256438799) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (161850653902046565950009) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (80925326946281235899297) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (161850653902046565950009) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((865432212435 : Int) * (549755813888) - (1014070609467) * (274877906944)) * (549755813888) = (716793815403) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (865432212435) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1014070609467) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (716793815403) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((3461728849747 : Int) * (1099511627776) - (2028141218909) * (1099511627776)) * (549755813888) = (716793815419) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (3461728849747) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2028141218909) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (716793815419) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F02.g q11EdgeS005G001082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (716793815403) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (716793815419) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (716793815403)) * (54975581388800000000000) = (15580198732559527383381) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (716793815403) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (15580198732559527383381) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (716793815419)) * (164926744166400000000000) = (46740596198721908031439) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (716793815419) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (46740596198721908031439) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F02.g q11EdgeS005G001082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15580198732559527383381) (54975581388800000000000)), (Li2Lean.P0.Q11Data.N3.frac (46740596198721908031439) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((5151476044989 : Int) * (1099511627776) - (3461728849747) * (1099511627776)) * (549755813888) = (844873597621) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (5151476044989) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3461728849747) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (844873597621) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((643934505625 : Int) * (274877906944) - (865432212435) * (137438953472)) * (274877906944) = (422436798815) * (137438953472) * (274877906944) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (643934505625) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (865432212435) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (422436798815) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F03.g q11EdgeS005G001082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (844873597621) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (422436798815) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (844873597621)) * (274877906944000000000000) = (1883374134228134536769) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (844873597621) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1883374134228134536769) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (422436798815)) * (27487790694400000000000) = (188337413424819714407) * (500000000000) * (274877906944) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (422436798815) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (188337413424819714407) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F03.g q11EdgeS005G001082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1883374134228134536769) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (188337413424819714407) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0709 : ((7051182360403 : Int) * (137438953472) - (643934505625) * (1099511627776)) * (1099511627776) = (1899706315403) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (7051182360403) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (643934505625) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1899706315403) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((7051182360413 : Int) * (1099511627776) - (5151476044989) * (1099511627776)) * (34359738368) = (59365822357) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (7051182360413) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (5151476044989) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (59365822357) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F04.g q11EdgeS005G001082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1899706315403) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (59365822357) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1899706315403)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1899706315403) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (59365822357)) * (1) = (0) * (1) * (34359738368) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (59365822357) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F04.g q11EdgeS005G001082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (498872732921809472389120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (124718183230452368097280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((902979814373 : Int) * (498872732921809472389120000000000000000000000000) - (2434490109013221498296782801022603950632123237693) * (1099511627776)) * (124718183230452368097280000000000000000000000000) = (-506197051162464989692292106763366570505626024267) * (1099511627776) * (498872732921809472389120000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (902979814373) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2434490109013221498296782801022603950632123237693) (498872732921809472389120000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-506197051162464989692292106763366570505626024267) (124718183230452368097280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (3990981863374475779112960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (3990981863374475779112960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((902979814917 : Int) * (3990981863374475779112960000000000000000000000000) - (19475920864321984211630812564598443162007333047511) * (1099511627776)) * (3990981863374475779112960000000000000000000000000) = (-16198305627440493283781549325088383805317879922511) * (1099511627776) * (3990981863374475779112960000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (902979814917) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (19475920864321984211630812564598443162007333047511) (3990981863374475779112960000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16198305627440493283781549325088383805317879922511) (3990981863374475779112960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082E0.g q11EdgeS005G001082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G001082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F00.g q11EdgeS005G001082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-506197051162464989692292106763366570505626024267) (124718183230452368097280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16198305627440493283781549325088383805317879922511) (3990981863374475779112960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (25769803776000000000000) + (117740515081) * (1)) * (25769803776000000000000) = (117740515081) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (117740515081) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (117740515081) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (470962062991) * (1)) * (103079215104000000000000) = (470962062991) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (470962062991) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (470962062991) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (117740515081) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (470962062991) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((117740515081 : Int) * (1) + (0) * (25769803776000000000000)) * (25769803776000000000000) = (117740515081) * (25769803776000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (117740515081) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (117740515081) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((470962062991 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (470962062991) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (470962062991) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (470962062991) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (117740515081) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (470962062991) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((117740515081 : Int) * (1649267441664000000000) + (22196172301177957027) * (25769803776000000000000)) * (206158430208000000000000) = (2774521538589168749023) * (25769803776000000000000) * (1649267441664000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (117740515081) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (22196172301177957027) (1649267441664000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2774521538589168749023) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((470962062991 : Int) * (16492674416640000000000) + (221961723050552526547) * (103079215104000000000000)) * (412316860416000000000000) = (5549043078147661415639) * (103079215104000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (470962062991) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (221961723050552526547) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5549043078147661415639) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2774521538589168749023) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5549043078147661415639) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((2774521538589168749023 : Int) * (412316860416000000000000) + (9057173245366925996113) * (206158430208000000000000)) * (137438953472000000000000) = (4868738774181754498053) * (206158430208000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (2774521538589168749023) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (9057173245366925996113) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4868738774181754498053) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((5549043078147661415639 : Int) * (82463372083200000000000) + (1811434649404487814469) * (412316860416000000000000)) * (25769803776000000000000) = (912888520323131280499) * (412316860416000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (5549043078147661415639) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1811434649404487814469) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (912888520323131280499) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4868738774181754498053) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (912888520323131280499) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((4868738774181754498053 : Int) * (8246337208320000000000) + (189399094063632459139) * (137438953472000000000000)) * (412316860416000000000000) = (24076171025726886451109) * (137438953472000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (4868738774181754498053) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (189399094063632459139) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24076171025726886451109) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((912888520323131280499 : Int) * (1649267441664000000000) + (37879818821073825967) * (25769803776000000000000)) * (206158430208000000000000) = (12038085515219278489867) * (25769803776000000000000) * (1649267441664000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (912888520323131280499) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (37879818821073825967) (1649267441664000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12038085515219278489867) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24076171025726886451109) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (12038085515219278489867) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((24076171025726886451109 : Int) * (25769803776000000000000) + (589948257269623439179) * (412316860416000000000000)) * (137438953472000000000000) = (11171781047346953825991) * (412316860416000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (24076171025726886451109) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (589948257269623439179) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11171781047346953825991) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (429496729600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((12038085515219278489867 : Int) * (429496729600000000000) + (9832470969236419267) * (206158430208000000000000)) * (206158430208000000000000) = (16757671580452759738027) * (206158430208000000000000) * (429496729600000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (12038085515219278489867) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (9832470969236419267) (429496729600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16757671580452759738027) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11171781047346953825991) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (16757671580452759738027) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((11171781047346953825991 : Int) * (20615843020800000000000) + (434110545089119487519) * (137438953472000000000000)) * (412316860416000000000000) = (42197554043823251228353) * (137438953472000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (11171781047346953825991) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (434110545089119487519) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (42197554043823251228353) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((16757671580452759738027 : Int) * (5153960755200000000000) + (108527639155092371849) * (206158430208000000000000)) * (68719476736000000000000) = (7032925715552151537329) * (206158430208000000000000) * (5153960755200000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (16757671580452759738027) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (108527639155092371849) (5153960755200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7032925715552151537329) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (42197554043823251228353) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7032925715552151537329) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((42197554043823251228353 : Int) * (1610612736000000000000) + (26392616530968478757) * (412316860416000000000000)) * (27487790694400000000000) = (3263604258383412119343) * (412316860416000000000000) * (1610612736000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (42197554043823251228353) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (26392616530968478757) (1610612736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3263604258383412119343) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((7032925715552151537329 : Int) * (103079215104000000000000) + (1689127512263232639869) * (68719476736000000000000)) * (8246337208320000000000) = (979081286847316795669) * (68719476736000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (7032925715552151537329) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1689127512263232639869) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (979081286847316795669) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P07.g q11EdgeS005G001082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3263604258383412119343) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (979081286847316795669) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (3263604258383412119343)) * (13743895347200000000000) = (3263604258383412119343) * (1) * (27487790694400000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (3263604258383412119343) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3263604258383412119343) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (979081286847316795669)) * (4123168604160000000000) = (979081286847316795669) * (1) * (8246337208320000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (979081286847316795669) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (979081286847316795669) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P07.g q11EdgeS005G001082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3263604258383412119343) (13743895347200000000000)), (Li2Lean.P0.Q11Data.N3.frac (979081286847316795669) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (124718183230452368097280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (191567129441974837397422080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-506197051162464989692292106763366570505626024267 : Int) * (4123168604160000000000) - (979081286847316795669) * (124718183230452368097280000000000000000000000000)) * (191567129441974837397422080000000000000000000000000) = (-823007907048605243574586965432053808126139864289737) * (124718183230452368097280000000000000000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-506197051162464989692292106763366570505626024267) (124718183230452368097280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (979081286847316795669) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-823007907048605243574586965432053808126139864289737) (191567129441974837397422080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (3990981863374475779112960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (127711419627983224931614720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-16198305627440493283781549325088383805317879922511 : Int) * (13743895347200000000000) - (3263604258383412119343) * (3990981863374475779112960000000000000000000000000)) * (127711419627983224931614720000000000000000000000000) = (-548671937431075788344174837082146060506054725879727) * (3990981863374475779112960000000000000000000000000) * (13743895347200000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-16198305627440493283781549325088383805317879922511) (3990981863374475779112960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (3263604258383412119343) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-548671937431075788344174837082146060506054725879727) (127711419627983224931614720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082E0.g q11EdgeS005G001082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G001082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F00.g q11EdgeS005G001082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P07.g q11EdgeS005G001082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-823007907048605243574586965432053808126139864289737) (191567129441974837397422080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-548671937431075788344174837082146060506054725879727) (127711419627983224931614720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (80925326946281235899297) * (1)) * (103079215104000000000000) = (80925326946281235899297) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (80925326946281235899297) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (80925326946281235899297) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (161850653902046565950009) * (1)) * (206158430208000000000000) = (161850653902046565950009) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (161850653902046565950009) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (161850653902046565950009) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (80925326946281235899297) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (161850653902046565950009) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((80925326946281235899297 : Int) * (54975581388800000000000) + (15580198732559527383381) * (103079215104000000000000)) * (824633720832000000000000) = (881105596558642797945091) * (103079215104000000000000) * (54975581388800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (80925326946281235899297) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (15580198732559527383381) (54975581388800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (881105596558642797945091) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((161850653902046565950009 : Int) * (164926744166400000000000) + (46740596198721908031439) * (206158430208000000000000)) * (824633720832000000000000) = (881105596601795803957231) * (206158430208000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (161850653902046565950009) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (46740596198721908031439) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (881105596601795803957231) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F02.g q11EdgeS005G001082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (881105596558642797945091) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (881105596601795803957231) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((881105596558642797945091 : Int) * (274877906944000000000000) + (1883374134228134536769) * (824633720832000000000000)) * (412316860416000000000000) = (443377859480663600777699) * (824633720832000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (881105596558642797945091) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1883374134228134536769) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (443377859480663600777699) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((881105596601795803957231 : Int) * (27487790694400000000000) + (188337413424819714407) * (824633720832000000000000)) * (824633720832000000000000) = (886755719004540395389441) * (824633720832000000000000) * (27487790694400000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (881105596601795803957231) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (188337413424819714407) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (886755719004540395389441) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F02.g q11EdgeS005G001082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F03.g q11EdgeS005G001082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (443377859480663600777699) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (886755719004540395389441) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((443377859480663600777699 : Int) * (1) + (0) * (412316860416000000000000)) * (412316860416000000000000) = (443377859480663600777699) * (412316860416000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (443377859480663600777699) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (443377859480663600777699) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((886755719004540395389441 : Int) * (1) + (0) * (824633720832000000000000)) * (824633720832000000000000) = (886755719004540395389441) * (824633720832000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (886755719004540395389441) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (886755719004540395389441) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F02.g q11EdgeS005G001082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F03.g q11EdgeS005G001082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F04.g q11EdgeS005G001082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (443377859480663600777699) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (886755719004540395389441) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (191567129441974837397422080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (510845678511932899726458880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-823007907048605243574586965432053808126139864289737 : Int) * (824633720832000000000000) - (886755719004540395389441) * (191567129441974837397422080000000000000000000000000)) * (510845678511932899726458880000000000000000000000000) = (-2744016885180551447855163794132256767707698248132007) * (191567129441974837397422080000000000000000000000000) * (824633720832000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-823007907048605243574586965432053808126139864289737) (191567129441974837397422080000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (886755719004540395389441) (824633720832000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2744016885180551447855163794132256767707698248132007) (510845678511932899726458880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (127711419627983224931614720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (766268517767899349589688320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-548671937431075788344174837082146060506054725879727 : Int) * (412316860416000000000000) - (443377859480663600777699) * (127711419627983224931614720000000000000000000000000)) * (766268517767899349589688320000000000000000000000000) = (-4116025324122706239291221907520751834522279283012737) * (127711419627983224931614720000000000000000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-548671937431075788344174837082146060506054725879727) (127711419627983224931614720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (443377859480663600777699) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4116025324122706239291221907520751834522279283012737) (766268517767899349589688320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082E0.g q11EdgeS005G001082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G001082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F00.g q11EdgeS005G001082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P07.g q11EdgeS005G001082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F02.g q11EdgeS005G001082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F03.g q11EdgeS005G001082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F04.g q11EdgeS005G001082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2744016885180551447855163794132256767707698248132007) (510845678511932899726458880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4116025324122706239291221907520751834522279283012737) (766268517767899349589688320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (549755813888) - (-16287693995) * (51539607552000000000000)) * (51539607552000000000000) = (5988984882456708314171) * (51539607552000000000000) * (549755813888) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-16287693995) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5988984882456708314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-32575388073) * (103079215104000000000000)) * (103079215104000000000000) = (11977969772779219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-32575388073) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11977969772779219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G001082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5988984882456708314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (11977969772779219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (5988984882456708314171)) * (25769803776000000000000) = (5988984882456708314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (5988984882456708314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5988984882456708314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (11977969772779219454039)) * (51539607552000000000000) = (11977969772779219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (11977969772779219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11977969772779219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G001082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5988984882456708314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (11977969772779219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (510845678511932899726458880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (1532537035535798699179376640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-2744016885180551447855163794132256767707698248132007 : Int) * (51539607552000000000000) - (11977969772779219454039) * (510845678511932899726458880000000000000000000000000)) * (1532537035535798699179376640000000000000000000000000) = (-8588217168233700177534752088108115304067450213146021) * (510845678511932899726458880000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-2744016885180551447855163794132256767707698248132007) (510845678511932899726458880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (11977969772779219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-8588217168233700177534752088108115304067450213146021) (1532537035535798699179376640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (766268517767899349589688320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (766268517767899349589688320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-4116025324122706239291221907520751834522279283012737 : Int) * (25769803776000000000000) - (5988984882456708314171) * (766268517767899349589688320000000000000000000000000)) * (766268517767899349589688320000000000000000000000000) = (-4294108580351783813488361363588882206505462876762737) * (766268517767899349589688320000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-4116025324122706239291221907520751834522279283012737) (766268517767899349589688320000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (5988984882456708314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4294108580351783813488361363588882206505462876762737) (766268517767899349589688320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082E0.g q11EdgeS005G001082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G001082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F00.g q11EdgeS005G001082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P07.g q11EdgeS005G001082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F02.g q11EdgeS005G001082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F03.g q11EdgeS005G001082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F04.g q11EdgeS005G001082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G001082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8588217168233700177534752088108115304067450213146021) (1532537035535798699179376640000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4294108580351783813488361363588882206505462876762737) (766268517767899349589688320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G001082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8588217168233700177534752088108115304067450213146021) (1532537035535798699179376640000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4294108580351783813488361363588882206505462876762737) (766268517767899349589688320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G001082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082E0.g q11EdgeS005G001082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G001082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F00.g q11EdgeS005G001082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P07.g q11EdgeS005G001082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F02.g q11EdgeS005G001082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F03.g q11EdgeS005G001082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F04.g q11EdgeS005G001082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G001082FS48.v))) q11EdgeS005G001082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082E0.g q11EdgeS005G001082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G001082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F00.g q11EdgeS005G001082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P00.g q11EdgeS005G001082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P01.g q11EdgeS005G001082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P02.g q11EdgeS005G001082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P03.g q11EdgeS005G001082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P04.g q11EdgeS005G001082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P05.g q11EdgeS005G001082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P06.g q11EdgeS005G001082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082P07.g q11EdgeS005G001082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F01.g q11EdgeS005G001082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F02.g q11EdgeS005G001082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F03.g q11EdgeS005G001082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G001082F04.g q11EdgeS005G001082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G001082FS48.v))) = q11EdgeS005G001082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G001082DCore_exact : q11DIcore q11EdgeS005G001082Xp q11EdgeS005G001082Yp q11EdgeS005G001082PE q11EdgeS005G001082FE q11EdgeS005G001082E0 q11EdgeS005G001082E2 q11LiteralS005G001082FS48 = q11EdgeS005G001082D := by
  refine q11DICore082_exact q11EdgeS005G001082Xp q11EdgeS005G001082Yp q11EdgeS005G001082PE q11EdgeS005G001082FE q11EdgeS005G001082E0 q11EdgeS005G001082E2 q11LiteralS005G001082FS48 q11EdgeGlobals082L11 q11EdgeS005G001082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G001082Xp = N3.frac (-1847908570219800000) (1522438760137358009) := by simp only [q11EdgeS005G001082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G001082Yp = N3.frac (109361523928545015939) (304487752027471601800) := by simp only [q11EdgeS005G001082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G001082FS48.c0 = N3.frac (-533982829725102822296700162709467749541341468860953824351092641092502288653993423232753306980432317736335086203810442718107131587240443305056164036502976516963524361189820334889371620987935243771867334392131529391543618109265586418147394840698775860757971213962481028866146460328001030306929734453015284374021040925119196229909715339190600625892109283251011141051064722278151876244227685865492586098004665688052747464074862000570082907098561458606664150638470895476184837456041878771924393160894810681651814797327191817791839361297786433757260303130740500360847906621011517352177466373569246614218891288992266038620595862169247187466582750161643537710039600126137441409350210313924359748188593622911325988921806793075473890681425588407420897593944680757175133193695370253324625336751003332255815722573493317993014296768746511259581907212189285046125191297579897728864887679) (577978850524867242574505023721112099384955465875984118654241155609077350663685622298702618238217073114935920431122008910992657783361575487018229931251230723719443393906083342852717119778527208213168237956028138773726800947193702304584992817737373290249923598473386848791102842205248568505079397216746422169402682849796075551988685205660485056849051757651287670893581830344585716493559187763571265916754227346674981060761127016927286032605413423002338120443911023104027299349455358405673290418310962545673504733938722163119268945936266595395222258871195632652867536690007385879229961241068056538027307124780509447245630017083863013934825375858820891031806703554207006881827214344338718593554141722797983859057426531544683210951891394743502011945221223762780713872190325376543915475324551070365053782683448628385751444485542575250262987603399211141272093054420102271135112321) := by simp only [q11LiteralS005G001082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G001082FS48.c1 = N3.frac (64732213184807213921908381392564179438528713302269481775140463328655739625409907375780387149213242124871976873831283646912293703218678025101109685921403003596237480344000373483164320905603411609642161850128355821382460375412931208270918937718997797511780596601425569389028060419367287275072803711070950037135347297843800561717036671340371799738959243799707566874949715930950247134793829421978437630359944069086764991524906858203058420082949897369220183350235216726533524081677740562118870847465097798773064404131277298763920645198732361978925460275492665633336450359893221281330893496472259161398919922932611465980843337959257285437458573869618658287693623153357643682125773928146989056577683239459676140847312965496204038427772097768228895455513049149318554811076768597183245132541672943200219079605527185149083004035597859886886319828595804438405429478419400540851367350016540841596071111) (879937404578694258101953005357094534627458091360783182730048393140417091028828763056423849400220380328220965053491082848161953064899555302843329409929038361554207919518300900124487855428706041311310686137649650867458806102747220504447359865941498782388919253393069584962253967156164239446202243920168686590634360425579416751742404432370835641325079622477484477047444204508531102026873875752772362608794880922364868699841283040472132789286346488215223795594834514133804486934455812246777004494557920588779584870139082260309715150487952766472258106156958376284477182553282621929290236666365455000584463584752867769324287718307285496042073675661864081795203220998489432813539588779786336199914118324942703417630764189570253117311169335060046517889588289879380208540091284611344795324582167659878114192086061693090621411659625978574625229941923267498491067446911705449957998091983459158403928889) := by simp only [q11LiteralS005G001082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G001082FS48.s0 = N3.frac (-221182931558514877528653186096571558043483922159102349240470469336431567357216982575660629888990641834623041989579585936928005715368834550033128324343519629714370382795729325493725505259545744539550599862404664090365395002983523647404407263546618552054707677219111048376817679977522652985279191908915215601627479739488696978145711043610161895281310207606065206248445825697863348843312141611823191511356134668124572967878961635686047014185057726307332679738078580589425639956581201316915461548559903778950240886129951214261177385865348583463135475178249330987554605477710587476934084108916644940564965788481423892776879853784540303149224530189272197545103931181796986325551736664276129717912700120252043767405388256017950896713015879652771426153572319799161523560177849988608289223274421050674056304550577834436382451964075367781955955553610408596159252190496962272000000000) (577978850524867242574505023721112099384955465875984118654241155609077350663685622298702618238217073114935920431122008910992657783361575487018229931251230723719443393906083342852717119778527208213168237956028138773726800947193702304584992817737373290249923598473386848791102842205248568505079397216746422169402682849796075551988685205660485056849051757651287670893581830344585716493559187763571265916754227346674981060761127016927286032605413423002338120443911023104027299349455358405673290418310962545673504733938722163119268945936266595395222258871195632652867536690007385879229961241068056538027307124780509447245630017083863013934825375858820891031806703554207006881827214344338718593554141722797983859057426531544683210951891394743502011945221223762780713872190325376543915475324551070365053782683448628385751444485542575250262987603399211141272093054420102271135112321) := by simp only [q11LiteralS005G001082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G001082FS48.s1 = N3.frac (-877553175911799280975864124450778321706392017468723878435832797031710066870701917450048038558859327035464111814689353326008098099277990748231871966469284347132957950467828667442253221237601542625418005226126265656833334851537104995803170915738700934320936157672749833722945485176393091388186301840019283594093023851536979260041829580964967124503986738521895194881492195773235877001697600715001472678946539607369493776323199161987864738325112229609030666599330015799123883796455892929735958030929057987878622818775618389808174941879840900579172909157552947763167948454175513822515113667763469590076989470852473506325701946089147715400257949213815510614593874233385167384708078422262005284777935824419235229828843939044263067385847936746342354970965558193638227391720677772784059235226659399746903046846267527074672879582031721496647186965666312477438770855867227163513860526390171126000000000) (879937404578694258101953005357094534627458091360783182730048393140417091028828763056423849400220380328220965053491082848161953064899555302843329409929038361554207919518300900124487855428706041311310686137649650867458806102747220504447359865941498782388919253393069584962253967156164239446202243920168686590634360425579416751742404432370835641325079622477484477047444204508531102026873875752772362608794880922364868699841283040472132789286346488215223795594834514133804486934455812246777004494557920588779584870139082260309715150487952766472258106156958376284477182553282621929290236666365455000584463584752867769324287718307285496042073675661864081795203220998489432813539588779786336199914118324942703417630764189570253117311169335060046517889588289879380208540091284611344795324582167659878114192086061693090621411659625978574625229941923267498491067446911705449957998091983459158403928889) := by simp only [q11LiteralS005G001082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G001082FS48.v.lo = N3.frac (-32575388073) (1099511627776) := by simp only [q11LiteralS005G001082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G001082FS48.v.hi = N3.frac (-16287693995) (549755813888) := by simp only [q11LiteralS005G001082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G001082FS48.d.lo = N3.frac (421691387875) (1099511627776) := by simp only [q11LiteralS005G001082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G001082FS48.d.hi = N3.frac (210845694359) (549755813888) := by simp only [q11LiteralS005G001082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G001082P00.g.lo = N3.frac (357751439559) (1099511627776) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G001082P00.g.hi = N3.frac (178875719967) (549755813888) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G001082P00.l.lo = N3.frac (142393893945) (274877906944) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G001082P00.l.hi = N3.frac (1139151152141) (2199023255552) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G001082P00.a.lo = N3.frac (952513251833) (1099511627776) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G001082P00.a.hi = N3.frac (952513251835) (1099511627776) := by simp only [q11EdgeS005G001082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G001082PE.getD 0 dflt).g.lo = q11EdgeS005G001082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G001082PE.getD 0 dflt).g.lo = N3.frac (357751439559) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G001082PE.getD 0 dflt).g.hi = q11EdgeS005G001082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G001082PE.getD 0 dflt).g.hi = N3.frac (178875719967) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G001082PE.getD 0 dflt).l.lo = q11EdgeS005G001082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G001082PE.getD 0 dflt).l.lo = N3.frac (142393893945) (274877906944) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G001082PE.getD 0 dflt).l.hi = q11EdgeS005G001082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G001082PE.getD 0 dflt).l.hi = N3.frac (1139151152141) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G001082PE.getD 0 dflt).a.lo = q11EdgeS005G001082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G001082PE.getD 0 dflt).a.lo = N3.frac (952513251833) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G001082PE.getD 0 dflt).a.hi = q11EdgeS005G001082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G001082PE.getD 0 dflt).a.hi = N3.frac (952513251835) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-1847908570219800000 : Int) * 1 < (0 : Int) * 1522438760137358009 := by decide +kernel
  have hBridge38 : q11EdgeS005G001082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-1847908570219800000 : Int) * (1139151152141 : Int) * (52310597479621928931989389312 : Int) = (-32891362137767393306415496875 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) = N3.frac (-32891362137767393306415496875) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-1847908570219800000 : Int) * (142393893945 : Int) * (6538824684952741116498673664 : Int) = (-4111420265123981039673609375 : Int) * 1522438760137358009 * 274877906944 := by decide +kernel
  have hBridge48 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) = N3.frac (-4111420265123981039673609375) (6538824684952741116498673664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := by decide +kernel
  have hInt50 : 0 < (304487752027471601800 : Int) := by decide +kernel
  have hInt51 : (0 : Int) * 304487752027471601800 ≤ (109361523928545015939 : Int) * 1 := by decide +kernel
  have hBridge52 : (0 : Rat) ≤ q11EdgeS005G001082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (109361523928545015939 : Int) * (952513251833 : Int) * (334787823869580345164732091596800 : Int) = (104168300782590854264381705966187 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo) = N3.frac (104168300782590854264381705966187) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (109361523928545015939 : Int) * (952513251835 : Int) * (66957564773916069032946418319360 : Int) = (20833660156561915462447759199613 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi) = N3.frac (20833660156561915462447759199613) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-32891362137767393306415496875 : Int) * 334787823869580345164732091596800 + (104168300782590854264381705966187 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-106336416899120462896677474033813 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) = N3.frac (-106336416899120462896677474033813) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-4111420265123981039673609375 : Int) * 66957564773916069032946418319360 + (20833660156561915462447759199613 : Int) * 6538824684952741116498673664) * (66957564773916069032946418319360 : Int) = (-21267283358307650383810000800387 : Int) * 6538824684952741116498673664 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) = N3.frac (-21267283358307650383810000800387) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G001082P01.g.lo = N3.frac (290471145221) (1099511627776) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G001082P01.g.hi = N3.frac (290471145227) (1099511627776) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G001082P01.l.lo = N3.frac (1013579279923) (2199023255552) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G001082P01.l.hi = N3.frac (1013579279927) (2199023255552) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G001082P01.a.lo = N3.frac (28010905545) (34359738368) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G001082P01.a.hi = N3.frac (448174488721) (549755813888) := by simp only [q11EdgeS005G001082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G001082PE.getD 1 dflt).g.lo = q11EdgeS005G001082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G001082PE.getD 1 dflt).g.lo = N3.frac (290471145221) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G001082PE.getD 1 dflt).g.hi = q11EdgeS005G001082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G001082PE.getD 1 dflt).g.hi = N3.frac (290471145227) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G001082PE.getD 1 dflt).l.lo = q11EdgeS005G001082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G001082PE.getD 1 dflt).l.lo = N3.frac (1013579279923) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G001082PE.getD 1 dflt).l.hi = q11EdgeS005G001082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G001082PE.getD 1 dflt).l.hi = N3.frac (1013579279927) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G001082PE.getD 1 dflt).a.lo = q11EdgeS005G001082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G001082PE.getD 1 dflt).a.lo = N3.frac (28010905545) (34359738368) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G001082PE.getD 1 dflt).a.hi = q11EdgeS005G001082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G001082PE.getD 1 dflt).a.hi = N3.frac (448174488721) (549755813888) := hBridge89.trans hBridge78
  have hInt91 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1847908570219800000 : Int) * (1013579279927 : Int) * (52310597479621928931989389312 : Int) = (-29265653718348703126843040625 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) = N3.frac (-29265653718348703126843040625) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1847908570219800000 : Int) * (1013579279923 : Int) * (52310597479621928931989389312 : Int) = (-29265653718233208841204303125 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) = N3.frac (-29265653718233208841204303125) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2092423899184877157279575572480 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (109361523928545015939 : Int) * (28010905545 : Int) * (2092423899184877157279575572480 : Int) = (612663063403946354149569696351 : Int) * 304487752027471601800 * 34359738368 := by decide +kernel
  have hBridge105 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo) = N3.frac (612663063403946354149569696351) (2092423899184877157279575572480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (109361523928545015939 : Int) * (448174488721 : Int) * (167393911934790172582366045798400 : Int) = (49013045072425069855894120724019 : Int) * 304487752027471601800 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi) = N3.frac (49013045072425069855894120724019) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (2092423899184877157279575572480 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (2092423899184877157279575572480 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-29265653718348703126843040625 : Int) * 2092423899184877157279575572480 + (612663063403946354149569696351 : Int) * 52310597479621928931989389312) * (2092423899184877157279575572480 : Int) = (-557963085330001770924151928649 : Int) * 52310597479621928931989389312 * 2092423899184877157279575572480 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) = N3.frac (-557963085330001770924151928649) (2092423899184877157279575572480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-29265653718233208841204303125 : Int) * 167393911934790172582366045798400 + (49013045072425069855894120724019 : Int) * 52310597479621928931989389312) * (167393911934790172582366045798400 : Int) = (-44637046825921198435959649275981 : Int) * 52310597479621928931989389312 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) = N3.frac (-44637046825921198435959649275981) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G001082P02.g.lo = N3.frac (115535239061) (549755813888) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G001082P02.g.hi = N3.frac (231070478127) (1099511627776) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G001082P02.l.lo = N3.frac (13863043317) (34359738368) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G001082P02.l.hi = N3.frac (443617386145) (1099511627776) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G001082P02.a.lo = N3.frac (833360532533) (1099511627776) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G001082P02.a.hi = N3.frac (833360532535) (1099511627776) := by simp only [q11EdgeS005G001082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G001082PE.getD 2 dflt).g.lo = q11EdgeS005G001082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G001082PE.getD 2 dflt).g.lo = N3.frac (115535239061) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G001082PE.getD 2 dflt).g.hi = q11EdgeS005G001082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G001082PE.getD 2 dflt).g.hi = N3.frac (231070478127) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G001082PE.getD 2 dflt).l.lo = q11EdgeS005G001082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G001082PE.getD 2 dflt).l.lo = N3.frac (13863043317) (34359738368) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G001082PE.getD 2 dflt).l.hi = q11EdgeS005G001082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G001082PE.getD 2 dflt).l.hi = N3.frac (443617386145) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G001082PE.getD 2 dflt).a.lo = q11EdgeS005G001082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G001082PE.getD 2 dflt).a.lo = N3.frac (833360532533) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G001082PE.getD 2 dflt).a.hi = q11EdgeS005G001082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G001082PE.getD 2 dflt).a.hi = N3.frac (833360532535) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-1847908570219800000 : Int) * (443617386145 : Int) * (26155298739810964465994694656 : Int) = (-12808818277435185376947984375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) = N3.frac (-12808818277435185376947984375) (26155298739810964465994694656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (817353085619092639562334208 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-1847908570219800000 : Int) * (13863043317 : Int) * (817353085619092639562334208 : Int) = (-400275571168947243923071875 : Int) * 1522438760137358009 * 34359738368 := by decide +kernel
  have hBridge148 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) = N3.frac (-400275571168947243923071875) (817353085619092639562334208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (109361523928545015939 : Int) * (833360532533 : Int) * (334787823869580345164732091596800 : Int) = (91137577819712696722788013043487 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo) = N3.frac (91137577819712696722788013043487) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (109361523928545015939 : Int) * (833360532535 : Int) * (66957564773916069032946418319360 : Int) = (18227515563986283954129020615073 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi) = N3.frac (18227515563986283954129020615073) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-12808818277435185376947984375 : Int) * 334787823869580345164732091596800 + (91137577819712696722788013043487 : Int) * 26155298739810964465994694656) * (334787823869580345164732091596800 : Int) = (-72815296131457676102146186956513 : Int) * 26155298739810964465994694656 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) = N3.frac (-72815296131457676102146186956513) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (817353085619092639562334208 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-400275571168947243923071875 : Int) * 66957564773916069032946418319360 + (18227515563986283954129020615073 : Int) * 817353085619092639562334208) * (66957564773916069032946418319360 : Int) = (-14563059226173874268049027384927 : Int) * 817353085619092639562334208 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) = N3.frac (-14563059226173874268049027384927) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G001082P03.g.lo = N3.frac (11221787533) (68719476736) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G001082P03.g.hi = N3.frac (44887150133) (274877906944) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G001082P03.l.lo = N3.frac (761785003051) (2199023255552) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G001082P03.l.hi = N3.frac (761785003053) (2199023255552) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G001082P03.a.lo = N3.frac (762720637587) (1099511627776) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G001082P03.a.hi = N3.frac (762720637589) (1099511627776) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G001082PE.getD 3 dflt).g.lo = q11EdgeS005G001082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G001082PE.getD 3 dflt).g.lo = N3.frac (11221787533) (68719476736) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G001082PE.getD 3 dflt).g.hi = q11EdgeS005G001082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G001082PE.getD 3 dflt).g.hi = N3.frac (44887150133) (274877906944) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G001082PE.getD 3 dflt).l.lo = q11EdgeS005G001082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G001082PE.getD 3 dflt).l.lo = N3.frac (761785003051) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G001082PE.getD 3 dflt).l.hi = q11EdgeS005G001082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G001082PE.getD 3 dflt).l.hi = N3.frac (761785003053) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G001082PE.getD 3 dflt).a.lo = q11EdgeS005G001082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G001082PE.getD 3 dflt).a.lo = N3.frac (762720637587) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G001082PE.getD 3 dflt).a.hi = q11EdgeS005G001082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G001082PE.getD 3 dflt).a.hi = N3.frac (762720637589) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-1847908570219800000 : Int) * (761785003053 : Int) * (52310597479621928931989389312 : Int) = (-21995453684477425123141396875 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) = N3.frac (-21995453684477425123141396875) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-1847908570219800000 : Int) * (761785003051 : Int) * (52310597479621928931989389312 : Int) = (-21995453684419677980322028125 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) = N3.frac (-21995453684419677980322028125) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (109361523928545015939 : Int) * (762720637587 : Int) * (334787823869580345164732091596800 : Int) = (83412291258265811586225157499193 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo) = N3.frac (83412291258265811586225157499193) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (109361523928545015939 : Int) * (762720637589 : Int) * (334787823869580345164732091596800 : Int) = (83412291258484534634082247531071 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi) = N3.frac (83412291258484534634082247531071) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-21995453684477425123141396875 : Int) * 334787823869580345164732091596800 + (83412291258265811586225157499193 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-57358612322389709201879782500807 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) = N3.frac (-57358612322389709201879782500807) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-21995453684419677980322028125 : Int) * 334787823869580345164732091596800 + (83412291258484534634082247531071 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-57358612321801404439978732468929 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) = N3.frac (-57358612321801404439978732468929) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G001082P04.g.lo = N3.frac (135781271227) (1099511627776) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G001082P04.g.hi = N3.frac (135781271231) (1099511627776) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G001082P04.l.lo = N3.frac (639532114023) (2199023255552) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G001082P04.l.hi = N3.frac (639532114025) (2199023255552) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G001082P04.a.lo = N3.frac (683644482363) (1099511627776) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G001082P04.a.hi = N3.frac (683644482365) (1099511627776) := by simp only [q11EdgeS005G001082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G001082PE.getD 4 dflt).g.lo = q11EdgeS005G001082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G001082PE.getD 4 dflt).g.lo = N3.frac (135781271227) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G001082PE.getD 4 dflt).g.hi = q11EdgeS005G001082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G001082PE.getD 4 dflt).g.hi = N3.frac (135781271231) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G001082PE.getD 4 dflt).l.lo = q11EdgeS005G001082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G001082PE.getD 4 dflt).l.lo = N3.frac (639532114023) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G001082PE.getD 4 dflt).l.hi = q11EdgeS005G001082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G001082PE.getD 4 dflt).l.hi = N3.frac (639532114025) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G001082PE.getD 4 dflt).a.lo = q11EdgeS005G001082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G001082PE.getD 4 dflt).a.lo = N3.frac (683644482363) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G001082PE.getD 4 dflt).a.hi = q11EdgeS005G001082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G001082PE.getD 4 dflt).a.hi = N3.frac (683644482365) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-1847908570219800000 : Int) * (639532114025 : Int) * (52310597479621928931989389312 : Int) = (-18465576163087247701760859375 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) = N3.frac (-18465576163087247701760859375) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-1847908570219800000 : Int) * (639532114023 : Int) * (52310597479621928931989389312 : Int) = (-18465576163029500558941490625 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) = N3.frac (-18465576163029500558941490625) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (109361523928545015939 : Int) * (683644482363 : Int) * (334787823869580345164732091596800 : Int) = (74764402416558995621361239383857 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo) = N3.frac (74764402416558995621361239383857) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (109361523928545015939 : Int) * (683644482365 : Int) * (66957564773916069032946418319360 : Int) = (14952880483355543733843665883147 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi) = N3.frac (14952880483355543733843665883147) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-18465576163087247701760859375 : Int) * 334787823869580345164732091596800 + (74764402416558995621361239383857 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-43415285027199389669908260616143 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) = N3.frac (-43415285027199389669908260616143) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-18465576163029500558941490625 : Int) * 66957564773916069032946418319360 + (14952880483355543733843665883147 : Int) * 52310597479621928931989389312) * (66957564773916069032946418319360 : Int) = (-8683057005322216981601442116853 : Int) * 52310597479621928931989389312 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) = N3.frac (-8683057005322216981601442116853) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G001082P05.g.lo = N3.frac (12434704847) (137438953472) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G001082P05.g.hi = N3.frac (24869409695) (274877906944) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G001082P05.l.lo = N3.frac (261759544345) (1099511627776) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G001082P05.l.hi = N3.frac (523519088693) (2199023255552) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G001082P05.a.lo = N3.frac (595500530259) (1099511627776) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G001082P05.a.hi = N3.frac (595500530261) (1099511627776) := by simp only [q11EdgeS005G001082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G001082PE.getD 5 dflt).g.lo = q11EdgeS005G001082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G001082PE.getD 5 dflt).g.lo = N3.frac (12434704847) (137438953472) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G001082PE.getD 5 dflt).g.hi = q11EdgeS005G001082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G001082PE.getD 5 dflt).g.hi = N3.frac (24869409695) (274877906944) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G001082PE.getD 5 dflt).l.lo = q11EdgeS005G001082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G001082PE.getD 5 dflt).l.lo = N3.frac (261759544345) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G001082PE.getD 5 dflt).l.hi = q11EdgeS005G001082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G001082PE.getD 5 dflt).l.hi = N3.frac (523519088693) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G001082PE.getD 5 dflt).a.lo = q11EdgeS005G001082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G001082PE.getD 5 dflt).a.lo = N3.frac (595500530259) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G001082PE.getD 5 dflt).a.hi = q11EdgeS005G001082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G001082PE.getD 5 dflt).a.hi = N3.frac (595500530261) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-1847908570219800000 : Int) * (523519088693 : Int) * (52310597479621928931989389312 : Int) = (-15115865791710223354761271875 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) = N3.frac (-15115865791710223354761271875) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-1847908570219800000 : Int) * (261759544345 : Int) * (26155298739810964465994694656 : Int) = (-7557932895811801320266109375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) = N3.frac (-7557932895811801320266109375) (26155298739810964465994694656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (109361523928545015939 : Int) * (595500530259 : Int) * (334787823869580345164732091596800 : Int) = (65124845489380873818026106798201 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo) = N3.frac (65124845489380873818026106798201) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (109361523928545015939 : Int) * (595500530261 : Int) * (334787823869580345164732091596800 : Int) = (65124845489599596865883196830079 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi) = N3.frac (65124845489599596865883196830079) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-15115865791710223354761271875 : Int) * 334787823869580345164732091596800 + (65124845489380873818026106798201 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-31616695577564555652446033201799 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) = N3.frac (-31616695577564555652446033201799) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-7557932895811801320266109375 : Int) * 334787823869580345164732091596800 + (65124845489599596865883196830079 : Int) * 26155298739810964465994694656) * (334787823869580345164732091596800 : Int) = (-31616695576791460033523003169921 : Int) * 26155298739810964465994694656 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) = N3.frac (-31616695576791460033523003169921) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G001082P06.g.lo = N3.frac (17533086275) (274877906944) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G001082P06.g.hi = N3.frac (17533086285) (274877906944) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G001082P06.l.lo = N3.frac (104390712257) (549755813888) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G001082P06.l.hi = N3.frac (208781424585) (1099511627776) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G001082P06.a.lo = N3.frac (497971353141) (1099511627776) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G001082P06.a.hi = N3.frac (497971353143) (1099511627776) := by simp only [q11EdgeS005G001082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G001082PE.getD 6 dflt).g.lo = q11EdgeS005G001082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G001082PE.getD 6 dflt).g.lo = N3.frac (17533086275) (274877906944) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G001082PE.getD 6 dflt).g.hi = q11EdgeS005G001082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G001082PE.getD 6 dflt).g.hi = N3.frac (17533086285) (274877906944) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G001082PE.getD 6 dflt).l.lo = q11EdgeS005G001082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G001082PE.getD 6 dflt).l.lo = N3.frac (104390712257) (549755813888) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G001082PE.getD 6 dflt).l.hi = q11EdgeS005G001082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G001082PE.getD 6 dflt).l.hi = N3.frac (208781424585) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G001082PE.getD 6 dflt).a.lo = q11EdgeS005G001082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G001082PE.getD 6 dflt).a.lo = N3.frac (497971353141) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G001082PE.getD 6 dflt).a.hi = q11EdgeS005G001082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G001082PE.getD 6 dflt).a.hi = N3.frac (497971353143) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-1847908570219800000 : Int) * (208781424585 : Int) * (26155298739810964465994694656 : Int) = (-6028265371770630477715359375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge335 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) = N3.frac (-6028265371770630477715359375) (26155298739810964465994694656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-1847908570219800000 : Int) * (104390712257 : Int) * (13077649369905482232997347328 : Int) = (-3014132684860303453813884375 : Int) * 1522438760137358009 * 549755813888 := by decide +kernel
  have hBridge340 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) = N3.frac (-3014132684860303453813884375) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (109361523928545015939 : Int) * (497971353141 : Int) * (334787823869580345164732091596800 : Int) = (54458906052259411782475242714399 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo) = N3.frac (54458906052259411782475242714399) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (109361523928545015939 : Int) * (497971353143 : Int) * (334787823869580345164732091596800 : Int) = (54458906052478134830332332746277 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi) = N3.frac (54458906052478134830332332746277) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-6028265371770630477715359375 : Int) * 334787823869580345164732091596800 + (54458906052259411782475242714399 : Int) * 26155298739810964465994694656) * (334787823869580345164732091596800 : Int) = (-22702890706404658332281357285601 : Int) * 26155298739810964465994694656 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) = N3.frac (-22702890706404658332281357285601) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-3014132684860303453813884375 : Int) * 334787823869580345164732091596800 + (54458906052478134830332332746277 : Int) * 13077649369905482232997347328) * (334787823869580345164732091596800 : Int) = (-22702890679945633587303107253723 : Int) * 13077649369905482232997347328 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) = N3.frac (-22702890679945633587303107253723) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G001082P07.g.lo = N3.frac (5872472765) (137438953472) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G001082P07.g.hi = N3.frac (46979782695) (1099511627776) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G001082P07.l.lo = N3.frac (326138140083) (2199023255552) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G001082P07.l.hi = N3.frac (163069071455) (1099511627776) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G001082P07.a.lo = N3.frac (391255590835) (1099511627776) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G001082P07.a.hi = N3.frac (391255590837) (1099511627776) := by simp only [q11EdgeS005G001082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G001082PE.getD 7 dflt).g.lo = q11EdgeS005G001082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G001082PE.getD 7 dflt).g.lo = N3.frac (5872472765) (137438953472) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G001082PE.getD 7 dflt).g.hi = q11EdgeS005G001082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G001082PE.getD 7 dflt).g.hi = N3.frac (46979782695) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G001082PE.getD 7 dflt).l.lo = q11EdgeS005G001082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G001082PE.getD 7 dflt).l.lo = N3.frac (326138140083) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G001082PE.getD 7 dflt).l.hi = q11EdgeS005G001082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G001082PE.getD 7 dflt).l.hi = N3.frac (163069071455) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G001082PE.getD 7 dflt).a.lo = q11EdgeS005G001082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G001082PE.getD 7 dflt).a.lo = N3.frac (391255590835) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G001082PE.getD 7 dflt).a.hi = q11EdgeS005G001082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G001082PE.getD 7 dflt).a.hi = N3.frac (391255590837) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-1847908570219800000 : Int) * (163069071455 : Int) * (26155298739810964465994694656 : Int) = (-4708386479366866425872015625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) = N3.frac (-4708386479366866425872015625) (26155298739810964465994694656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-1847908570219800000 : Int) * (326138140083 : Int) * (52310597479621928931989389312 : Int) = (-9416772877108146476566303125 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) = N3.frac (-9416772877108146476566303125) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (108521174674094115126331310080 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (109361523928545015939 : Int) * (391255590835 : Int) * (108521174674094115126331310080 : Int) = (13869791785827834856761081789 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo) = N3.frac (13869791785827834856761081789) (108521174674094115126331310080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (109361523928545015939 : Int) * (391255590837 : Int) * (334787823869580345164732091596800 : Int) = (42788307659497593580965027350943 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi) = N3.frac (42788307659497593580965027350943) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (108521174674094115126331310080 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-4708386479366866425872015625 : Int) * 108521174674094115126331310080 + (13869791785827834856761081789 : Int) * 26155298739810964465994694656) * (66957564773916069032946418319360 : Int) = (-3495807855323403943610772536187 : Int) * 26155298739810964465994694656 * 108521174674094115126331310080 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)) = N3.frac (-3495807855323403943610772536187) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-9416772877108146476566303125 : Int) * 334787823869580345164732091596800 + (42788307659497593580965027350943 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-17479038753994543869059312649057 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)) = N3.frac (-17479038753994543869059312649057) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G001082P08.g.lo = N3.frac (7240605641) (274877906944) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G001082P08.g.hi = N3.frac (3620302821) (137438953472) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G001082P08.l.lo = N3.frac (63507952243) (549755813888) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G001082P08.l.hi = N3.frac (254031808977) (2199023255552) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G001082P08.a.lo = N3.frac (69068068613) (274877906944) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G001082P08.a.hi = N3.frac (138136137227) (549755813888) := by simp only [q11EdgeS005G001082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G001082PE.getD 8 dflt).g.lo = q11EdgeS005G001082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G001082PE.getD 8 dflt).g.lo = N3.frac (7240605641) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G001082PE.getD 8 dflt).g.hi = q11EdgeS005G001082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G001082PE.getD 8 dflt).g.hi = N3.frac (3620302821) (137438953472) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G001082PE.getD 8 dflt).l.lo = q11EdgeS005G001082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G001082PE.getD 8 dflt).l.lo = N3.frac (63507952243) (549755813888) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G001082PE.getD 8 dflt).l.hi = q11EdgeS005G001082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G001082PE.getD 8 dflt).l.hi = N3.frac (254031808977) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G001082PE.getD 8 dflt).a.lo = q11EdgeS005G001082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G001082PE.getD 8 dflt).a.lo = N3.frac (69068068613) (274877906944) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G001082PE.getD 8 dflt).a.hi = q11EdgeS005G001082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G001082PE.getD 8 dflt).a.hi = N3.frac (138136137227) (549755813888) := hBridge425.trans hBridge414
  have hInt427 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-1847908570219800000 : Int) * (254031808977 : Int) * (52310597479621928931989389312 : Int) = (-7334805576828709757861634375 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) = N3.frac (-7334805576828709757861634375) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-1847908570219800000 : Int) * (63507952243 : Int) * (13077649369905482232997347328 : Int) = (-1833701394171085475203303125 : Int) * 1522438760137358009 * 549755813888 := by decide +kernel
  have hBridge436 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) = N3.frac (-1833701394171085475203303125) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (109361523928545015939 : Int) * (69068068613 : Int) * (83696955967395086291183022899200 : Int) = (7553389238318988470134030622607 : Int) * 304487752027471601800 * 274877906944 := by decide +kernel
  have hBridge441 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo) = N3.frac (7553389238318988470134030622607) (83696955967395086291183022899200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (109361523928545015939 : Int) * (138136137227 : Int) * (167393911934790172582366045798400 : Int) = (15106778476747338464196606261153 : Int) * 304487752027471601800 * 549755813888 := by decide +kernel
  have hBridge446 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi) = N3.frac (15106778476747338464196606261153) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-7334805576828709757861634375 : Int) * 83696955967395086291183022899200 + (7553389238318988470134030622607 : Int) * 52310597479621928931989389312) * (83696955967395086291183022899200 : Int) = (-4182299684606947142444584377393 : Int) * 52310597479621928931989389312 * 83696955967395086291183022899200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo)) = N3.frac (-4182299684606947142444584377393) (83696955967395086291183022899200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-1833701394171085475203303125 : Int) * 167393911934790172582366045798400 + (15106778476747338464196606261153 : Int) * 13077649369905482232997347328) * (167393911934790172582366045798400 : Int) = (-8364599368642555618405673738847 : Int) * 13077649369905482232997347328 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi)) = N3.frac (-8364599368642555618405673738847) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G001082F00.g.lo = N3.frac (918884780135) (1099511627776) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G001082F00.g.hi = N3.frac (918884780175) (1099511627776) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G001082F00.l.lo = N3.frac (1833494608025) (2199023255552) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G001082F00.l.hi = N3.frac (1833494608061) (2199023255552) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G001082F00.a.lo = N3.frac (296568366613) (274877906944) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G001082F00.a.hi = N3.frac (593136733227) (549755813888) := by simp only [q11EdgeS005G001082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G001082FE.getD 0 dflt).g.lo = q11EdgeS005G001082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G001082FE.getD 0 dflt).g.lo = N3.frac (918884780135) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G001082FE.getD 0 dflt).g.hi = q11EdgeS005G001082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G001082FE.getD 0 dflt).g.hi = N3.frac (918884780175) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G001082FE.getD 0 dflt).l.lo = q11EdgeS005G001082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G001082FE.getD 0 dflt).l.lo = N3.frac (1833494608025) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G001082FE.getD 0 dflt).l.hi = q11EdgeS005G001082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G001082FE.getD 0 dflt).l.hi = N3.frac (1833494608061) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G001082FE.getD 0 dflt).a.lo = q11EdgeS005G001082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G001082FE.getD 0 dflt).a.lo = N3.frac (296568366613) (274877906944) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G001082FE.getD 0 dflt).a.hi = q11EdgeS005G001082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G001082FE.getD 0 dflt).a.hi = N3.frac (593136733227) (549755813888) := hBridge473.trans hBridge462
  have hInt475 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-1847908570219800000 : Int) * (1833494608061 : Int) * (52310597479621928931989389312 : Int) = (-52939537495120548400340746875 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) = N3.frac (-52939537495120548400340746875) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-1847908570219800000 : Int) * (1833494608025 : Int) * (52310597479621928931989389312 : Int) = (-52939537494081099829592109375 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) = N3.frac (-52939537494081099829592109375) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (109361523928545015939 : Int) * (296568366613 : Int) * (83696955967395086291183022899200 : Int) = (32433168521797110302671280444607 : Int) * 304487752027471601800 * 274877906944 := by decide +kernel
  have hBridge489 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo) = N3.frac (32433168521797110302671280444607) (83696955967395086291183022899200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (109361523928545015939 : Int) * (593136733227 : Int) * (167393911934790172582366045798400 : Int) = (64866337043703582129271105905153 : Int) * 304487752027471601800 * 549755813888 := by decide +kernel
  have hBridge494 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi) = N3.frac (64866337043703582129271105905153) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-52939537495120548400340746875 : Int) * 83696955967395086291183022899200 + (32433168521797110302671280444607 : Int) * 52310597479621928931989389312) * (83696955967395086291183022899200 : Int) = (-52270091470395767137873914555393 : Int) * 52310597479621928931989389312 * 83696955967395086291183022899200 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)) = N3.frac (-52270091470395767137873914555393) (83696955967395086291183022899200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-52939537494081099829592109375 : Int) * 167393911934790172582366045798400 + (64866337043703582129271105905153 : Int) * 52310597479621928931989389312) * (167393911934790172582366045798400 : Int) = (-104540182937355937325423644094847 : Int) * 52310597479621928931989389312 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)) = N3.frac (-104540182937355937325423644094847) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G001082F01.g.lo = N3.frac (2028141218909) (1099511627776) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G001082F01.g.hi = N3.frac (1014070609467) (549755813888) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G001082F01.l.lo = N3.frac (1285162029327) (1099511627776) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G001082F01.l.hi = N3.frac (642581014667) (549755813888) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G001082F01.a.lo = N3.frac (1348213990113) (1099511627776) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G001082F01.a.hi = N3.frac (1348213990115) (1099511627776) := by simp only [q11EdgeS005G001082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G001082FE.getD 1 dflt).g.lo = q11EdgeS005G001082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G001082FE.getD 1 dflt).g.lo = N3.frac (2028141218909) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G001082FE.getD 1 dflt).g.hi = q11EdgeS005G001082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G001082FE.getD 1 dflt).g.hi = N3.frac (1014070609467) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G001082FE.getD 1 dflt).l.lo = q11EdgeS005G001082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G001082FE.getD 1 dflt).l.lo = N3.frac (1285162029327) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G001082FE.getD 1 dflt).l.hi = q11EdgeS005G001082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G001082FE.getD 1 dflt).l.hi = N3.frac (642581014667) (549755813888) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G001082FE.getD 1 dflt).a.lo = q11EdgeS005G001082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G001082FE.getD 1 dflt).a.lo = N3.frac (1348213990113) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G001082FE.getD 1 dflt).a.hi = q11EdgeS005G001082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G001082FE.getD 1 dflt).a.hi = N3.frac (1348213990115) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-1847908570219800000 : Int) * (642581014667 : Int) * (13077649369905482232997347328 : Int) = (-18553608813495067237715728125 : Int) * 1522438760137358009 * 549755813888 := by decide +kernel
  have hBridge527 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) = N3.frac (-18553608813495067237715728125) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (42391083857068013721223168 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-1847908570219800000 : Int) * (1285162029327 : Int) * (42391083857068013721223168 : Int) = (-60141357579883337885840625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge532 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) = N3.frac (-60141357579883337885840625) (42391083857068013721223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (109361523928545015939 : Int) * (1348213990113 : Int) * (334787823869580345164732091596800 : Int) = (147442736540542003037658373411107 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo) = N3.frac (147442736540542003037658373411107) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (109361523928545015939 : Int) * (1348213990115 : Int) * (66957564773916069032946418319360 : Int) = (29488547308152145217103092688597 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi) = N3.frac (29488547308152145217103092688597) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-18553608813495067237715728125 : Int) * 334787823869580345164732091596800 + (147442736540542003037658373411107 : Int) * 13077649369905482232997347328) * (334787823869580345164732091596800 : Int) = (-327529649084931718247864266588893 : Int) * 13077649369905482232997347328 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) = N3.frac (-327529649084931718247864266588893) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (42391083857068013721223168 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-60141357579883337885840625 : Int) * 66957564773916069032946418319360 + (29488547308152145217103092688597 : Int) * 42391083857068013721223168) * (66957564773916069032946418319360 : Int) = (-65505929816425184640339891311403 : Int) * 42391083857068013721223168 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) = N3.frac (-65505929816425184640339891311403) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G001082F02.g.lo = N3.frac (865432212435) (274877906944) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G001082F02.g.hi = N3.frac (3461728849747) (1099511627776) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G001082F02.l.lo = N3.frac (3141701575997) (2199023255552) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G001082F02.l.hi = N3.frac (3141701575999) (2199023255552) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G001082F02.a.lo = N3.frac (1437317812399) (1099511627776) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G001082F02.a.hi = N3.frac (1437317812401) (1099511627776) := by simp only [q11EdgeS005G001082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G001082FE.getD 2 dflt).g.lo = q11EdgeS005G001082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G001082FE.getD 2 dflt).g.lo = N3.frac (865432212435) (274877906944) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G001082FE.getD 2 dflt).g.hi = q11EdgeS005G001082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G001082FE.getD 2 dflt).g.hi = N3.frac (3461728849747) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G001082FE.getD 2 dflt).l.lo = q11EdgeS005G001082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G001082FE.getD 2 dflt).l.lo = N3.frac (3141701575997) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G001082FE.getD 2 dflt).l.hi = q11EdgeS005G001082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G001082FE.getD 2 dflt).l.hi = N3.frac (3141701575999) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G001082FE.getD 2 dflt).a.lo = q11EdgeS005G001082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G001082FE.getD 2 dflt).a.lo = N3.frac (1437317812399) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G001082FE.getD 2 dflt).a.hi = q11EdgeS005G001082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G001082FE.getD 2 dflt).a.hi = N3.frac (1437317812401) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-1847908570219800000 : Int) * (3141701575999 : Int) * (52310597479621928931989389312 : Int) = (-90712144802525069028665315625 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) = N3.frac (-90712144802525069028665315625) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-1847908570219800000 : Int) * (3141701575997 : Int) * (52310597479621928931989389312 : Int) = (-90712144802467321885845946875 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) = N3.frac (-90712144802467321885845946875) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (109361523928545015939 : Int) * (1437317812399 : Int) * (334787823869580345164732091596800 : Int) = (157187266333597214700438066827661 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo) = N3.frac (157187266333597214700438066827661) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (109361523928545015939 : Int) * (1437317812401 : Int) * (334787823869580345164732091596800 : Int) = (157187266333815937748295156859539 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi) = N3.frac (157187266333815937748295156859539) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-90712144802525069028665315625 : Int) * 334787823869580345164732091596800 + (157187266333597214700438066827661 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-423370460402563227083019953172339 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)) = N3.frac (-423370460402563227083019953172339) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-90712144802467321885845946875 : Int) * 334787823869580345164732091596800 + (157187266333815937748295156859539 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-423370460401974922321118903140461 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)) = N3.frac (-423370460401974922321118903140461) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G001082F03.g.lo = N3.frac (5151476044989) (1099511627776) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G001082F03.g.hi = N3.frac (643934505625) (137438953472) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G001082F03.l.lo = N3.frac (3602165504911) (2199023255552) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G001082F03.l.hi = N3.frac (1801082752457) (1099511627776) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G001082F03.a.lo = N3.frac (1493013791603) (1099511627776) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G001082F03.a.hi = N3.frac (1493013791605) (1099511627776) := by simp only [q11EdgeS005G001082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G001082FE.getD 3 dflt).g.lo = q11EdgeS005G001082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G001082FE.getD 3 dflt).g.lo = N3.frac (5151476044989) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G001082FE.getD 3 dflt).g.hi = q11EdgeS005G001082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G001082FE.getD 3 dflt).g.hi = N3.frac (643934505625) (137438953472) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G001082FE.getD 3 dflt).l.lo = q11EdgeS005G001082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G001082FE.getD 3 dflt).l.lo = N3.frac (3602165504911) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G001082FE.getD 3 dflt).l.hi = q11EdgeS005G001082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G001082FE.getD 3 dflt).l.hi = N3.frac (1801082752457) (1099511627776) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G001082FE.getD 3 dflt).a.lo = q11EdgeS005G001082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G001082FE.getD 3 dflt).a.lo = N3.frac (1493013791603) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G001082FE.getD 3 dflt).a.hi = q11EdgeS005G001082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G001082FE.getD 3 dflt).a.hi = N3.frac (1493013791605) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-1847908570219800000 : Int) * (1801082752457 : Int) * (26155298739810964465994694656 : Int) = (-52003691467818075710625759375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge623 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) = N3.frac (-52003691467818075710625759375) (26155298739810964465994694656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-1847908570219800000 : Int) * (3602165504911 : Int) * (52310597479621928931989389312 : Int) = (-104007382935549530707022465625 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) = N3.frac (-104007382935549530707022465625) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (109361523928545015939 : Int) * (1493013791603 : Int) * (334787823869580345164732091596800 : Int) = (163278263496039206290154459360217 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo) = N3.frac (163278263496039206290154459360217) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (109361523928545015939 : Int) * (1493013791605 : Int) * (66957564773916069032946418319360 : Int) = (32655652699251585867602309878419 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi) = N3.frac (32655652699251585867602309878419) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-52003691467818075710625759375 : Int) * 334787823869580345164732091596800 + (163278263496039206290154459360217 : Int) * 26155298739810964465994694656) * (334787823869580345164732091596800 : Int) = (-502368987292032162805855260639783 : Int) * 26155298739810964465994694656 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)) = N3.frac (-502368987292032162805855260639783) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-104007382935549530707022465625 : Int) * 66957564773916069032946418319360 + (32655652699251585867602309878419 : Int) * 52310597479621928931989389312) * (66957564773916069032946418319360 : Int) = (-100473797458251813437386446121581 : Int) * 52310597479621928931989389312 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)) = N3.frac (-100473797458251813437386446121581) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G001082F04.g.lo = N3.frac (7051182360403) (1099511627776) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G001082F04.g.hi = N3.frac (7051182360413) (1099511627776) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G001082F04.l.lo = N3.frac (498242208329) (274877906944) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G001082F04.l.hi = N3.frac (1992968833317) (1099511627776) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G001082F04.a.lo = N3.frac (765472315695) (549755813888) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G001082F04.a.hi = N3.frac (47842019731) (34359738368) := by simp only [q11EdgeS005G001082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G001082FE.getD 4 dflt).g.lo = q11EdgeS005G001082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G001082FE.getD 4 dflt).g.lo = N3.frac (7051182360403) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G001082FE.getD 4 dflt).g.hi = q11EdgeS005G001082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G001082FE.getD 4 dflt).g.hi = N3.frac (7051182360413) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G001082FE.getD 4 dflt).l.lo = q11EdgeS005G001082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G001082FE.getD 4 dflt).l.lo = N3.frac (498242208329) (274877906944) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G001082FE.getD 4 dflt).l.hi = q11EdgeS005G001082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G001082FE.getD 4 dflt).l.hi = N3.frac (1992968833317) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G001082FE.getD 4 dflt).a.lo = q11EdgeS005G001082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G001082FE.getD 4 dflt).a.lo = N3.frac (765472315695) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G001082FE.getD 4 dflt).a.hi = q11EdgeS005G001082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G001082FE.getD 4 dflt).a.hi = N3.frac (47842019731) (34359738368) := hBridge665.trans hBridge654
  have hInt667 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-1847908570219800000 : Int) * (1992968833317 : Int) * (26155298739810964465994694656 : Int) = (-57544127926053755878954321875 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.hi) = N3.frac (-57544127926053755878954321875) (26155298739810964465994694656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-1847908570219800000 : Int) * (498242208329 : Int) * (6538824684952741116498673664 : Int) = (-14386031981506220576886159375 : Int) * 1522438760137358009 * 274877906944 := by decide +kernel
  have hBridge676 : (q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.lo) = N3.frac (-14386031981506220576886159375) (6538824684952741116498673664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (33478782386958034516473209159680 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (109361523928545015939 : Int) * (765472315695 : Int) * (33478782386958034516473209159680 : Int) = (16742643793903501412575402972521 : Int) * 304487752027471601800 * 549755813888 := by decide +kernel
  have hBridge681 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.lo) = N3.frac (16742643793903501412575402972521) (33478782386958034516473209159680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (10462119495924385786397877862400 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (109361523928545015939 : Int) * (47842019731 : Int) * (10462119495924385786397877862400 : Int) = (5232076185601679286675347492409 : Int) * 304487752027471601800 * 34359738368 := by decide +kernel
  have hBridge686 : (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.hi) = N3.frac (5232076185601679286675347492409) (10462119495924385786397877862400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (26155298739810964465994694656 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (33478782386958034516473209159680 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (33478782386958034516473209159680 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-57544127926053755878954321875 : Int) * 33478782386958034516473209159680 + (16742643793903501412575402972521 : Int) * 26155298739810964465994694656) * (33478782386958034516473209159680 : Int) = (-56913839951445306112486129027479 : Int) * 26155298739810964465994694656 * 33478782386958034516473209159680 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.lo)) = N3.frac (-56913839951445306112486129027479) (33478782386958034516473209159680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (6538824684952741116498673664 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (10462119495924385786397877862400 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (10462119495924385786397877862400 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-14386031981506220576886159375 : Int) * 10462119495924385786397877862400 + (5232076185601679286675347492409 : Int) * 6538824684952741116498673664) * (10462119495924385786397877862400 : Int) = (-17785574984808273636342507507591 : Int) * 6538824684952741116498673664 * 10462119495924385786397877862400 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.hi)) = N3.frac (-17785574984808273636342507507591) (10462119495924385786397877862400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G001082E0.g.lo = N3.frac (515543757005) (1099511627776) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G001082E0.g.hi = N3.frac (257771878505) (549755813888) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G001082E0.l.lo = N3.frac (1383726473303) (2199023255552) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G001082E0.l.hi = N3.frac (1383726473305) (2199023255552) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G001082E0.a.lo = N3.frac (1047516805255) (1099511627776) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G001082E0.a.hi = N3.frac (1047516805257) (1099511627776) := by simp only [q11EdgeS005G001082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-1847908570219800000 : Int) * (1383726473305 : Int) * (52310597479621928931989389312 : Int) = (-39953125138442637541913109375 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) = N3.frac (-39953125138442637541913109375) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-1847908570219800000 : Int) * (1383726473303 : Int) * (52310597479621928931989389312 : Int) = (-39953125138384890399093740625 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) = N3.frac (-39953125138384890399093740625) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (109361523928545015939 : Int) * (1047516805255 : Int) * (66957564773916069032946418319360 : Int) = (22911606832689542399374866791889 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo) = N3.frac (22911606832689542399374866791889) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (109361523928545015939 : Int) * (1047516805257 : Int) * (334787823869580345164732091596800 : Int) = (114558034163666435044731423991323 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi) = N3.frac (114558034163666435044731423991323) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-39953125138442637541913109375 : Int) * 66957564773916069032946418319360 + (22911606832689542399374866791889 : Int) * 52310597479621928931989389312) * (66957564773916069032946418319360 : Int) = (-28228393344517033654273913208111 : Int) * 52310597479621928931989389312 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)) = N3.frac (-28228393344517033654273913208111) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-39953125138384890399093740625 : Int) * 334787823869580345164732091596800 + (114558034163666435044731423991323 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-141141966721996863509468516008677 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)) = N3.frac (-141141966721996863509468516008677) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G001082E2.g.lo = N3.frac (-58647040537) (1099511627776) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G001082E2.g.hi = N3.frac (-58647040377) (1099511627776) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G001082E2.l.lo = N3.frac (372928681955) (2199023255552) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G001082E2.l.hi = N3.frac (93232170655) (549755813888) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G001082E2.a.lo = N3.frac (-449425547869) (1099511627776) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G001082E2.a.hi = N3.frac (-449425547867) (1099511627776) := by simp only [q11EdgeS005G001082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-1847908570219800000 : Int) * (93232170655 : Int) * (13077649369905482232997347328 : Int) = (-2691945737087022569687015625 : Int) * 1522438760137358009 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.hi) = N3.frac (-2691945737087022569687015625) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-1847908570219800000 : Int) * (372928681955 : Int) * (52310597479621928931989389312 : Int) = (-10767782929147165291307953125 : Int) * 1522438760137358009 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.lo) = N3.frac (-10767782929147165291307953125) (52310597479621928931989389312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (109361523928545015939 : Int) * (-449425547869 : Int) * (334787823869580345164732091596800 : Int) = (-49149862807375096996414412483991 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.lo) = N3.frac (-49149862807375096996414412483991) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (109361523928545015939 : Int) * (-449425547867 : Int) * (334787823869580345164732091596800 : Int) = (-49149862807156373948557322452113 : Int) * 304487752027471601800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.hi) = N3.frac (-49149862807156373948557322452113) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-2691945737087022569687015625 : Int) * 334787823869580345164732091596800 + (-49149862807375096996414412483991 : Int) * 13077649369905482232997347328) * (334787823869580345164732091596800 : Int) = (-118063673676802874780402012483991 : Int) * 13077649369905482232997347328 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.lo)) = N3.frac (-118063673676802874780402012483991) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (52310597479621928931989389312 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-10767782929147165291307953125 : Int) * 334787823869580345164732091596800 + (-49149862807156373948557322452113 : Int) * 52310597479621928931989389312) * (334787823869580345164732091596800 : Int) = (-118063673553698231812928222452113 : Int) * 52310597479621928931989389312 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.hi)) = N3.frac (-118063673553698231812928222452113) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-106336416899120462896677474033813 : Int) * 167393911934790172582366045798400 - (-44637046825921198435959649275981 : Int) * 334787823869580345164732091596800) * (334787823869580345164732091596800 : Int) = (-17062323247278066024758175481851 : Int) * 334787823869580345164732091596800 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))) = N3.frac (-17062323247278066024758175481851) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (2092423899184877157279575572480 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-21267283358307650383810000800387 : Int) * 2092423899184877157279575572480 - (-557963085330001770924151928649 : Int) * 66957564773916069032946418319360) * (66957564773916069032946418319360 : Int) = (-3412464627747593714237139083619 : Int) * 66957564773916069032946418319360 * 2092423899184877157279575572480 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))) = N3.frac (-3412464627747593714237139083619) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-17062323247278066024758175481851 : Int) * (10462119495924385786397877862400000000000000 : Int) = (-39812087576982154057769076124319 : Int) * 93750000000 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)))) = N3.frac (-39812087576982154057769076124319) (10462119495924385786397877862400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-3412464627747593714237139083619 : Int) * (2092423899184877157279575572480000000000000 : Int) = (-7962417464744385333219991195111 : Int) * 93750000000 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)))) = N3.frac (-7962417464744385333219991195111) (2092423899184877157279575572480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 10462119495924385786397877862400000000000000 + (-39812087576982154057769076124319 : Int) * 1) * (10462119495924385786397877862400000000000000 : Int) = (-39812087576982154057769076124319 : Int) * 1 * 10462119495924385786397877862400000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) = N3.frac (-39812087576982154057769076124319) (10462119495924385786397877862400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 2092423899184877157279575572480000000000000 + (-7962417464744385333219991195111 : Int) * 1) * (2092423899184877157279575572480000000000000 : Int) = (-7962417464744385333219991195111 : Int) * 1 * 2092423899184877157279575572480000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) = N3.frac (-7962417464744385333219991195111) (2092423899184877157279575572480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (2092423899184877157279575572480 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-557963085330001770924151928649 : Int) * 66957564773916069032946418319360 - (-14563059226173874268049027384927 : Int) * 2092423899184877157279575572480) * (66957564773916069032946418319360 : Int) = (-3291759504386182401523834331841 : Int) * 2092423899184877157279575572480 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))) = N3.frac (-3291759504386182401523834331841) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-44637046825921198435959649275981 : Int) * 334787823869580345164732091596800 - (-72815296131457676102146186956513 : Int) * 167393911934790172582366045798400) * (334787823869580345164732091596800 : Int) = (-16458797520384720769773111595449 : Int) * 167393911934790172582366045798400 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))) = N3.frac (-16458797520384720769773111595449) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-3291759504386182401523834331841 : Int) * (1 : Int) = (0 : Int) * 1 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-16458797520384720769773111595449 : Int) * (1 : Int) = (0 : Int) * 1 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-39812087576982154057769076124319 : Int) * 1 + (0 : Int) * 10462119495924385786397877862400000000000000) * (10462119495924385786397877862400000000000000 : Int) = (-39812087576982154057769076124319 : Int) * 10462119495924385786397877862400000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) = N3.frac (-39812087576982154057769076124319) (10462119495924385786397877862400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-7962417464744385333219991195111 : Int) * 1 + (0 : Int) * 2092423899184877157279575572480000000000000) * (2092423899184877157279575572480000000000000 : Int) = (-7962417464744385333219991195111 : Int) * 2092423899184877157279575572480000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) = N3.frac (-7962417464744385333219991195111) (2092423899184877157279575572480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (10462119495924385786397877862400 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-72815296131457676102146186956513 : Int) * 334787823869580345164732091596800 - (-57358612321801404439978732468929 : Int) * 334787823869580345164732091596800) * (10462119495924385786397877862400 : Int) = (-483021369051758489442732952737 : Int) * 334787823869580345164732091596800 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))) = N3.frac (-483021369051758489442732952737) (10462119495924385786397877862400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-14563059226173874268049027384927 : Int) * 334787823869580345164732091596800 - (-57358612322389709201879782500807 : Int) * 66957564773916069032946418319360) * (83696955967395086291183022899200 : Int) = (-3864170952119915534591338605957 : Int) * 66957564773916069032946418319360 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))) = N3.frac (-3864170952119915534591338605957) (83696955967395086291183022899200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (10462119495924385786397877862400 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (52310597479621928931989389312000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-483021369051758489442732952737 : Int) * (52310597479621928931989389312000000000000 : Int) = (-693635793448167143004690773031807721487 : Int) * 15000000000 * 10462119495924385786397877862400 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)))) = N3.frac (-693635793448167143004690773031807721487) (52310597479621928931989389312000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (418484779836975431455915114496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-3864170952119915534591338605957 : Int) * (418484779836975431455915114496000000000000 : Int) = (-5549086347162923906801594549321218249707 : Int) * 15000000000 * 83696955967395086291183022899200 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)))) = N3.frac (-5549086347162923906801594549321218249707) (418484779836975431455915114496000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (52310597479621928931989389312000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-39812087576982154057769076124319 : Int) * 52310597479621928931989389312000000000000 + (-693635793448167143004690773031807721487 : Int) * 10462119495924385786397877862400000000000000) * (10462119495924385786397877862400000000000000 : Int) = (-138727158729445516177920308664130620421719 : Int) * 10462119495924385786397877862400000000000000 * 52310597479621928931989389312000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) = N3.frac (-138727158729445516177920308664130620421719) (10462119495924385786397877862400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (418484779836975431455915114496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (1046211949592438578639787786240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-7962417464744385333219991195111 : Int) * 418484779836975431455915114496000000000000 + (-5549086347162923906801594549321218249707 : Int) * 2092423899184877157279575572480000000000000) * (1046211949592438578639787786240000000000000 : Int) = (-13872715871888518499376179039913041221823 : Int) * 2092423899184877157279575572480000000000000 * 418484779836975431455915114496000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) = N3.frac (-13872715871888518499376179039913041221823) (1046211949592438578639787786240000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-57358612322389709201879782500807 : Int) * 66957564773916069032946418319360 - (-8683057005322216981601442116853 : Int) * 334787823869580345164732091596800) * (167393911934790172582366045798400 : Int) = (-6971663647889312146936285958271 : Int) * 334787823869580345164732091596800 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))) = N3.frac (-6971663647889312146936285958271) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-57358612321801404439978732468929 : Int) * 334787823869580345164732091596800 - (-43415285027199389669908260616143 : Int) * 334787823869580345164732091596800) * (167393911934790172582366045798400 : Int) = (-6971663647301007385035235926393 : Int) * 334787823869580345164732091596800 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))) = N3.frac (-6971663647301007385035235926393) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-6971663647889312146936285958271 : Int) * (20924238991848771572795755724800000000000000 : Int) = (-480903347173835084425373965036752049746453 : Int) * 375000000000 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)))) = N3.frac (-480903347173835084425373965036752049746453) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-6971663647301007385035235926393 : Int) * (20924238991848771572795755724800000000000000 : Int) = (-480903347133253991669676396259031656241299 : Int) * 375000000000 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)))) = N3.frac (-480903347133253991669676396259031656241299) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-138727158729445516177920308664130620421719 : Int) * 20924238991848771572795755724800000000000000 + (-480903347173835084425373965036752049746453 : Int) * 10462119495924385786397877862400000000000000) * (20924238991848771572795755724800000000000000 : Int) = (-758357664632726116781214582365013290589891 : Int) * 10462119495924385786397877862400000000000000 * 20924238991848771572795755724800000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) = N3.frac (-758357664632726116781214582365013290589891) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (1046211949592438578639787786240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-13872715871888518499376179039913041221823 : Int) * 20924238991848771572795755724800000000000000 + (-480903347133253991669676396259031656241299 : Int) * 1046211949592438578639787786240000000000000) * (20924238991848771572795755724800000000000000 : Int) = (-758357664571024361657199977057292480677759 : Int) * 1046211949592438578639787786240000000000000 * 20924238991848771572795755724800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) = N3.frac (-758357664571024361657199977057292480677759) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-43415285027199389669908260616143 : Int) * 334787823869580345164732091596800 - (-31616695576791460033523003169921 : Int) * 334787823869580345164732091596800) * (167393911934790172582366045798400 : Int) = (-5899294725203964818192628723111 : Int) * 334787823869580345164732091596800 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))) = N3.frac (-5899294725203964818192628723111) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-8683057005322216981601442116853 : Int) * 334787823869580345164732091596800 - (-31616695577564555652446033201799 : Int) * 66957564773916069032946418319360) * (167393911934790172582366045798400 : Int) = (-5899294724523264627780588691233 : Int) * 66957564773916069032946418319360 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))) = N3.frac (-5899294724523264627780588691233) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (418484779836975431455915114496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-5899294725203964818192628723111 : Int) * (418484779836975431455915114496000000000000 : Int) = (-10259038386853653793769802287961448818969 : Int) * 7500000000 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)))) = N3.frac (-10259038386853653793769802287961448818969) (418484779836975431455915114496000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (418484779836975431455915114496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-5899294724523264627780588691233 : Int) * (418484779836975431455915114496000000000000 : Int) = (-10259038385669897140022643481125555967007 : Int) * 7500000000 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)))) = N3.frac (-10259038385669897140022643481125555967007) (418484779836975431455915114496000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (418484779836975431455915114496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-758357664632726116781214582365013290589891 : Int) * 418484779836975431455915114496000000000000 + (-10259038386853653793769802287961448818969 : Int) * 20924238991848771572795755724800000000000000) * (20924238991848771572795755724800000000000000 : Int) = (-1271309583975408806469704696763085731538341 : Int) * 20924238991848771572795755724800000000000000 * 418484779836975431455915114496000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))))) = N3.frac (-1271309583975408806469704696763085731538341) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (418484779836975431455915114496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-758357664571024361657199977057292480677759 : Int) * 418484779836975431455915114496000000000000 + (-10259038385669897140022643481125555967007 : Int) * 20924238991848771572795755724800000000000000) * (20924238991848771572795755724800000000000000 : Int) = (-1271309583854519218658332151113570279028109 : Int) * 20924238991848771572795755724800000000000000 * 418484779836975431455915114496000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))))) = N3.frac (-1271309583854519218658332151113570279028109) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-31616695577564555652446033201799 : Int) * 334787823869580345164732091596800 - (-22702890679945633587303107253723 : Int) * 334787823869580345164732091596800) * (83696955967395086291183022899200 : Int) = (-2228451224404730516285731487019 : Int) * 334787823869580345164732091596800 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi))) = N3.frac (-2228451224404730516285731487019) (83696955967395086291183022899200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (2092423899184877157279575572480 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-31616695576791460033523003169921 : Int) * 334787823869580345164732091596800 - (-22702890706404658332281357285601 : Int) * 334787823869580345164732091596800) * (2092423899184877157279575572480 : Int) = (-55711280439917510632760286777 : Int) * 334787823869580345164732091596800 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo))) = N3.frac (-55711280439917510632760286777) (2092423899184877157279575572480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (2615529873981096446599469465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-2228451224404730516285731487019 : Int) * (2615529873981096446599469465600000000000000 : Int) = (-59733413362299302537201544080880561975363 : Int) * 93750000000 * 83696955967395086291183022899200 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)))) = N3.frac (-59733413362299302537201544080880561975363) (2615529873981096446599469465600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (2092423899184877157279575572480 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (65388246849527411164986736640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-55711280439917510632760286777 : Int) * (65388246849527411164986736640000000000000 : Int) = (-1493335329495268331931312470614140318529 : Int) * 93750000000 * 2092423899184877157279575572480 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)))) = N3.frac (-1493335329495268331931312470614140318529) (65388246849527411164986736640000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (2615529873981096446599469465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (4184847798369754314559151144960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-1271309583975408806469704696763085731538341 : Int) * 2615529873981096446599469465600000000000000 + (-59733413362299302537201544080880561975363 : Int) * 20924238991848771572795755724800000000000000) * (4184847798369754314559151144960000000000000 : Int) = (-349835378174760645353463409882026045468249 : Int) * 20924238991848771572795755724800000000000000 * 2615529873981096446599469465600000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi))))) = N3.frac (-349835378174760645353463409882026045468249) (4184847798369754314559151144960000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (65388246849527411164986736640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-1271309583854519218658332151113570279028109 : Int) * 65388246849527411164986736640000000000000 + (-1493335329495268331931312470614140318529 : Int) * 20924238991848771572795755724800000000000000) * (20924238991848771572795755724800000000000000 : Int) = (-1749176889293005084876352141710095180957389 : Int) * 20924238991848771572795755724800000000000000 * 65388246849527411164986736640000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo))))) = N3.frac (-1749176889293005084876352141710095180957389) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (2615529873981096446599469465600 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-22702890706404658332281357285601 : Int) * 334787823869580345164732091596800 - (-17479038753994543869059312649057 : Int) * 334787823869580345164732091596800) * (2615529873981096446599469465600 : Int) = (-40811343378204019243922223723 : Int) * 334787823869580345164732091596800 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi))) = N3.frac (-40811343378204019243922223723) (2615529873981096446599469465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-22702890679945633587303107253723 : Int) * 66957564773916069032946418319360 - (-3495807855323403943610772536187 : Int) * 334787823869580345164732091596800) * (83696955967395086291183022899200 : Int) = (-1305962850832153467312311143197 : Int) * 334787823869580345164732091596800 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo))) = N3.frac (-1305962850832153467312311143197) (83696955967395086291183022899200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (2615529873981096446599469465600 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (81735308561909263956233420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-40811343378204019243922223723 : Int) * (81735308561909263956233420800000000000000 : Int) = (-1275354480555271820246501484929109258759 : Int) * 93750000000 * 2615529873981096446599469465600 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)))) = N3.frac (-1275354480555271820246501484929109258759) (81735308561909263956233420800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (2615529873981096446599469465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-1305962850832153467312311143197 : Int) * (2615529873981096446599469465600000000000000 : Int) = (-40811339088069474903232338735802146285601 : Int) * 93750000000 * 83696955967395086291183022899200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)))) = N3.frac (-40811339088069474903232338735802146285601) (2615529873981096446599469465600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (4184847798369754314559151144960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (81735308561909263956233420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-349835378174760645353463409882026045468249 : Int) * 81735308561909263956233420800000000000000 + (-1275354480555271820246501484929109258759 : Int) * 4184847798369754314559151144960000000000000) * (20924238991848771572795755724800000000000000 : Int) = (-2075667637895952812750421429551982197583549 : Int) * 4184847798369754314559151144960000000000000 * 81735308561909263956233420800000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi))))) = N3.frac (-2075667637895952812750421429551982197583549) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (2615529873981096446599469465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-1749176889293005084876352141710095180957389 : Int) * 2615529873981096446599469465600000000000000 + (-40811339088069474903232338735802146285601 : Int) * 20924238991848771572795755724800000000000000) * (20924238991848771572795755724800000000000000 : Int) = (-2075667601997560884102210851596512351242197 : Int) * 20924238991848771572795755724800000000000000 * 2615529873981096446599469465600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo))))) = N3.frac (-2075667601997560884102210851596512351242197) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-3495807855323403943610772536187 : Int) * 167393911934790172582366045798400 - (-8364599368642555618405673738847 : Int) * 66957564773916069032946418319360) * (334787823869580345164732091596800 : Int) = (-749840539331908481242515203241 : Int) * 66957564773916069032946418319360 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))) = N3.frac (-749840539331908481242515203241) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-17479038753994543869059312649057 : Int) * 83696955967395086291183022899200 - (-4182299684606947142444584377393 : Int) * 334787823869580345164732091596800) * (66957564773916069032946418319360 : Int) = (-149968003113351059856195027897 : Int) * 334787823869580345164732091596800 * 83696955967395086291183022899200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))) = N3.frac (-149968003113351059856195027897) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (-749840539331908481242515203241 : Int) * (10462119495924385786397877862400000000000000 : Int) = (-23432516853872193192384630607533744932253 : Int) * 93750000000 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi)))) = N3.frac (-23432516853872193192384630607533744932253) (10462119495924385786397877862400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (-149968003113351059856195027897 : Int) * (2092423899184877157279575572480000000000000 : Int) = (-4686500097242231286134977601829184990701 : Int) * 93750000000 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo)))) = N3.frac (-4686500097242231286134977601829184990701) (2092423899184877157279575572480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (4184847798369754314559151144960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-2075667637895952812750421429551982197583549 : Int) * 10462119495924385786397877862400000000000000 + (-23432516853872193192384630607533744932253 : Int) * 20924238991848771572795755724800000000000000) * (4184847798369754314559151144960000000000000 : Int) = (-424506534320739439827038138153409937489611 : Int) * 20924238991848771572795755724800000000000000 * 10462119495924385786397877862400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))))) = N3.frac (-424506534320739439827038138153409937489611) (4184847798369754314559151144960000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-2075667601997560884102210851596512351242197 : Int) * 2092423899184877157279575572480000000000000 + (-4686500097242231286134977601829184990701 : Int) * 20924238991848771572795755724800000000000000) * (20924238991848771572795755724800000000000000 : Int) = (-2122532602969983196963560627614804201149207 : Int) * 20924238991848771572795755724800000000000000 * 2092423899184877157279575572480000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))))) = N3.frac (-2122532602969983196963560627614804201149207) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-327529649084931718247864266588893 : Int) * 167393911934790172582366045798400 - (-104540182937355937325423644094847 : Int) * 334787823869580345164732091596800) * (334787823869580345164732091596800 : Int) = (-118449283210219843597016978399199 : Int) * 334787823869580345164732091596800 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi))) = N3.frac (-118449283210219843597016978399199) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-65505929816425184640339891311403 : Int) * 83696955967395086291183022899200 - (-52270091470395767137873914555393 : Int) * 66957564773916069032946418319360) * (334787823869580345164732091596800 : Int) = (-118449283200542854650203798335443 : Int) * 66957564773916069032946418319360 * 83696955967395086291183022899200 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo))) = N3.frac (-118449283200542854650203798335443) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-118449283210219843597016978399199 : Int) * (20924238991848771572795755724800000000000000 : Int) = (-5760944380170999869819716722955377564208803 : Int) * 187500000000 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)))) = N3.frac (-5760944380170999869819716722955377564208803) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-118449283200542854650203798335443 : Int) * (20924238991848771572795755724800000000000000 : Int) = (-5760944379700346155595211689389708044118471 : Int) * 187500000000 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)))) = N3.frac (-5760944379700346155595211689389708044118471) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 20924238991848771572795755724800000000000000 + (-5760944380170999869819716722955377564208803 : Int) * 1) * (20924238991848771572795755724800000000000000 : Int) = (-5760944380170999869819716722955377564208803 : Int) * 1 * 20924238991848771572795755724800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi))))) = N3.frac (-5760944380170999869819716722955377564208803) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 20924238991848771572795755724800000000000000 + (-5760944379700346155595211689389708044118471 : Int) * 1) * (20924238991848771572795755724800000000000000 : Int) = (-5760944379700346155595211689389708044118471 : Int) * 1 * 20924238991848771572795755724800000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo))))) = N3.frac (-5760944379700346155595211689389708044118471) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-423370460402563227083019953172339 : Int) * 66957564773916069032946418319360 - (-65505929816425184640339891311403 : Int) * 334787823869580345164732091596800) * (83696955967395086291183022899200 : Int) = (-23960202830109325970330124153831 : Int) * 334787823869580345164732091596800 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi))) = N3.frac (-23960202830109325970330124153831) (83696955967395086291183022899200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (20924238991848771572795755724800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-423370460401974922321118903140461 : Int) * 334787823869580345164732091596800 - (-327529649084931718247864266588893 : Int) * 334787823869580345164732091596800) * (20924238991848771572795755724800 : Int) = (-5990050707315200254578414784473 : Int) * 334787823869580345164732091596800 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo))) = N3.frac (-5990050707315200254578414784473) (20924238991848771572795755724800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (8369695596739508629118302289920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-23960202830109325970330124153831 : Int) * (8369695596739508629118302289920000000000000 : Int) = (-520797911119890122542150356892767173950937 : Int) * 300000000000 * 83696955967395086291183022899200 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)))) = N3.frac (-520797911119890122542150356892767173950937) (8369695596739508629118302289920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (20924238991848771572795755724800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-5990050707315200254578414784473 : Int) * (2092423899184877157279575572480000000000000 : Int) = (-130199477775361655409682253415602679623271 : Int) * 300000000000 * 20924238991848771572795755724800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)))) = N3.frac (-130199477775361655409682253415602679623271) (2092423899184877157279575572480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (8369695596739508629118302289920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (41848477983697543145591511449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-5760944380170999869819716722955377564208803 : Int) * 8369695596739508629118302289920000000000000 + (-520797911119890122542150356892767173950937 : Int) * 20924238991848771572795755724800000000000000) * (41848477983697543145591511449600000000000000 : Int) = (-14125878315941450352350185230374590998172291 : Int) * 20924238991848771572795755724800000000000000 * 8369695596739508629118302289920000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi))))) = N3.frac (-14125878315941450352350185230374590998172291) (41848477983697543145591511449600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-5760944379700346155595211689389708044118471 : Int) * 2092423899184877157279575572480000000000000 + (-130199477775361655409682253415602679623271 : Int) * 20924238991848771572795755724800000000000000) * (20924238991848771572795755724800000000000000 : Int) = (-7062939157453962709692034223545734840351181 : Int) * 20924238991848771572795755724800000000000000 * 2092423899184877157279575572480000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo))))) = N3.frac (-7062939157453962709692034223545734840351181) (20924238991848771572795755724800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-502368987292032162805855260639783 : Int) * 334787823869580345164732091596800 - (-423370460401974922321118903140461 : Int) * 334787823869580345164732091596800) * (167393911934790172582366045798400 : Int) = (-39499263445028620242368178749661 : Int) * 334787823869580345164732091596800 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi))) = N3.frac (-39499263445028620242368178749661) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-100473797458251813437386446121581 : Int) * 334787823869580345164732091596800 - (-423370460402563227083019953172339 : Int) * 66957564773916069032946418319360) * (167393911934790172582366045798400 : Int) = (-39499263444347920051956138717783 : Int) * 66957564773916069032946418319360 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo))) = N3.frac (-39499263444347920051956138717783) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-39499263445028620242368178749661 : Int) * (83696955967395086291183022899200000000000000 : Int) = (-88050912352928178736499134723669092208329 : Int) * 500000000000 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)))) = N3.frac (-88050912352928178736499134723669092208329) (83696955967395086291183022899200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-39499263444347920051956138717783 : Int) * (83696955967395086291183022899200000000000000 : Int) = (-88050912351410776446504391996795777148187 : Int) * 500000000000 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)))) = N3.frac (-88050912351410776446504391996795777148187) (83696955967395086291183022899200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (41848477983697543145591511449600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-14125878315941450352350185230374590998172291 : Int) * 83696955967395086291183022899200000000000000 + (-88050912352928178736499134723669092208329 : Int) * 41848477983697543145591511449600000000000000) * (83696955967395086291183022899200000000000000 : Int) = (-28339807544235828883436869595472851088552911 : Int) * 41848477983697543145591511449600000000000000 * 83696955967395086291183022899200000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi))))) = N3.frac (-28339807544235828883436869595472851088552911) (83696955967395086291183022899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-7062939157453962709692034223545734840351181 : Int) * 83696955967395086291183022899200000000000000 + (-88050912351410776446504391996795777148187 : Int) * 20924238991848771572795755724800000000000000) * (83696955967395086291183022899200000000000000 : Int) = (-28339807542167261615214641286179735138552911 : Int) * 20924238991848771572795755724800000000000000 * 83696955967395086291183022899200000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo))))) = N3.frac (-28339807542167261615214641286179735138552911) (83696955967395086291183022899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (33478782386958034516473209159680 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-56913839951445306112486129027479 : Int) * 66957564773916069032946418319360 - (-100473797458251813437386446121581 : Int) * 33478782386958034516473209159680) * (66957564773916069032946418319360 : Int) = (-13353882444638798787585811933377 : Int) * 33478782386958034516473209159680 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi))) = N3.frac (-13353882444638798787585811933377) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (10462119495924385786397877862400 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-17785574984808273636342507507591 : Int) * 334787823869580345164732091596800 - (-502368987292032162805855260639783 : Int) * 10462119495924385786397877862400) * (334787823869580345164732091596800 : Int) = (-66769412221832593557104979603129 : Int) * 10462119495924385786397877862400 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo))) = N3.frac (-66769412221832593557104979603129) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-13353882444638798787585811933377 : Int) * (1 : Int) = (0 : Int) * 1 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-66769412221832593557104979603129 : Int) * (1 : Int) = (0 : Int) * 1 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-28339807544235828883436869595472851088552911 : Int) * 1 + (0 : Int) * 83696955967395086291183022899200000000000000) * (83696955967395086291183022899200000000000000 : Int) = (-28339807544235828883436869595472851088552911 : Int) * 83696955967395086291183022899200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi))))) = N3.frac (-28339807544235828883436869595472851088552911) (83696955967395086291183022899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-28339807542167261615214641286179735138552911 : Int) * 1 + (0 : Int) * 83696955967395086291183022899200000000000000) * (83696955967395086291183022899200000000000000 : Int) = (-28339807542167261615214641286179735138552911 : Int) * 83696955967395086291183022899200000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo))))) = N3.frac (-28339807542167261615214641286179735138552911) (83696955967395086291183022899200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-106336416899120462896677474033813 : Int) * 167393911934790172582366045798400 - (-8364599368642555618405673738847 : Int) * 334787823869580345164732091596800) * (334787823869580345164732091596800 : Int) = (-89607218161835351659866126556119 : Int) * 334787823869580345164732091596800 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))) = N3.frac (-89607218161835351659866126556119) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-21267283358307650383810000800387 : Int) * 83696955967395086291183022899200 - (-4182299684606947142444584377393 : Int) * 66957564773916069032946418319360) * (334787823869580345164732091596800 : Int) = (-89607218053110463349271666492363 : Int) * 66957564773916069032946418319360 * 83696955967395086291183022899200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))) = N3.frac (-89607218053110463349271666492363) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-28228393344517033654273913208111 : Int) * 334787823869580345164732091596800 - (-118063673553698231812928222452113 : Int) * 66957564773916069032946418319360) * (167393911934790172582366045798400 : Int) = (-11539146584443468229220671794221 : Int) * 66957564773916069032946418319360 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.hi))) = N3.frac (-11539146584443468229220671794221) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-141141966721996863509468516008677 : Int) * 334787823869580345164732091596800 - (-118063673676802874780402012483991 : Int) * 334787823869580345164732091596800) * (167393911934790172582366045798400 : Int) = (-11539146522596994364533251762343 : Int) * 334787823869580345164732091596800 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.lo))) = N3.frac (-11539146522596994364533251762343) (167393911934790172582366045798400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-89607218161835351659866126556119 : Int) * 167393911934790172582366045798400 + (-11539146584443468229220671794221 : Int) * 334787823869580345164732091596800) * (334787823869580345164732091596800 : Int) = (-112685511330722288118307470144561 : Int) * 334787823869580345164732091596800 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.hi)))) = N3.frac (-112685511330722288118307470144561) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-89607218053110463349271666492363 : Int) * 167393911934790172582366045798400 + (-11539146522596994364533251762343 : Int) * 334787823869580345164732091596800) * (334787823869580345164732091596800 : Int) = (-112685511098304452078338170017049 : Int) * 334787823869580345164732091596800 * 167393911934790172582366045798400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.lo)))) = N3.frac (-112685511098304452078338170017049) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (498872732921809472389120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-1847908570219800000 : Int) * (157148464642155793327314923 : Int) * (498872732921809472389120000000000000000 : Int) = (-1451979973045614531465199523369669650377 : Int) * 1522438760137358009 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G001082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-1451979973045614531465199523369669650377) (498872732921809472389120000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (3990981863374475779112960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-1847908570219800000 : Int) * (1257187716482548928405104471 : Int) * (3990981863374475779112960000000000000000 : Int) = (-11615839778315811401634866190848292163629 : Int) * 1522438760137358009 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G001082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-11615839778315811401634866190848292163629) (3990981863374475779112960000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (83696955967395086291183022899200 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-52270091470395767137873914555393 : Int) * 334787823869580345164732091596800 - (-141141966721996863509468516008677 : Int) * 83696955967395086291183022899200) * (66957564773916069032946418319360 : Int) = (-13587679831917241008405428442579 : Int) * 83696955967395086291183022899200 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi))) = N3.frac (-13587679831917241008405428442579) (66957564773916069032946418319360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (167393911934790172582366045798400 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-104540182937355937325423644094847 : Int) * 66957564773916069032946418319360 - (-28228393344517033654273913208111 : Int) * 167393911934790172582366045798400) * (334787823869580345164732091596800 : Int) = (-67938399152126706379477722149139 : Int) * 167393911934790172582366045798400 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo))) = N3.frac (-67938399152126706379477722149139) (334787823869580345164732091596800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (498872732921809472389120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (66957564773916069032946418319360 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (2043382714047731598905835520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-1451979973045614531465199523369669650377 : Int) * 66957564773916069032946418319360 + (-13587679831917241008405428442579 : Int) * 498872732921809472389120000000000000000) * (2043382714047731598905835520000000000000000 : Int) = (-6361973050402858391889923691892668596928567 : Int) * 498872732921809472389120000000000000000 * 66957564773916069032946418319360 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)))) = N3.frac (-6361973050402858391889923691892668596928567) (2043382714047731598905835520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (3990981863374475779112960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (2043382714047731598905835520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-11615839778315811401634866190848292163629 : Int) * 334787823869580345164732091596800 + (-67938399152126706379477722149139 : Int) * 3990981863374475779112960000000000000000) * (2043382714047731598905835520000000000000000 : Int) = (-6361973047260187542003980946191004054574923 : Int) * 3990981863374475779112960000000000000000 * 334787823869580345164732091596800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)))) = N3.frac (-6361973047260187542003980946191004054574923) (2043382714047731598905835520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (2043382714047731598905835520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (2043382714047731598905835520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-6361973050402858391889923691892668596928567 : Int) * 1 + (0 : Int) * 2043382714047731598905835520000000000000000) * (2043382714047731598905835520000000000000000 : Int) = (-6361973050402858391889923691892668596928567 : Int) * 2043382714047731598905835520000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)))) + (0 : Rat)) = N3.frac (-6361973050402858391889923691892668596928567) (2043382714047731598905835520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (2043382714047731598905835520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (2043382714047731598905835520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-6361973047260187542003980946191004054574923 : Int) * 1 + (0 : Int) * 2043382714047731598905835520000000000000000) * (2043382714047731598905835520000000000000000 : Int) = (-6361973047260187542003980946191004054574923 : Int) * 2043382714047731598905835520000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)))) + (0 : Rat)) = N3.frac (-6361973047260187542003980946191004054574923) (2043382714047731598905835520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (2043382714047731598905835520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (1021691357023865799452917760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-112685511330722288118307470144561 : Int) * 2043382714047731598905835520000000000000000 - (-6361973047260187542003980946191004054574923 : Int) * 334787823869580345164732091596800) * (1021691357023865799452917760000000000000000 : Int) = (2837097634071004756969069726804727491154649 : Int) * 334787823869580345164732091596800 * 2043382714047731598905835520000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.hi)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)))) + (0 : Rat))) = N3.frac (2837097634071004756969069726804727491154649) (1021691357023865799452917760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (334787823869580345164732091596800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (2043382714047731598905835520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (1021691357023865799452917760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-112685511098304452078338170017049 : Int) * 2043382714047731598905835520000000000000000 - (-6361973050402858391889923691892668596928567 : Int) * 334787823869580345164732091596800) * (1021691357023865799452917760000000000000000 : Int) = (2837097636351623128811361473579851754518971 : Int) * 334787823869580345164732091596800 * 2043382714047731598905835520000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.lo)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)))) + (0 : Rat))) = N3.frac (2837097636351623128811361473579851754518971) (1021691357023865799452917760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (4184847798369754314559151144960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-424506534320739439827038138153409937489611 : Int) * (2092423899184877157279575572480000000000000 : Int) = (-424506534320739439827038138153409937489611 : Int) * 1 * 4184847798369754314559151144960000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi)))))) = N3.frac (-424506534320739439827038138153409937489611) (2092423899184877157279575572480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (20924238991848771572795755724800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-2122532602969983196963560627614804201149207 : Int) * (10462119495924385786397877862400000000000000 : Int) = (-2122532602969983196963560627614804201149207 : Int) * 1 * 20924238991848771572795755724800000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo)))))) = N3.frac (-2122532602969983196963560627614804201149207) (10462119495924385786397877862400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (1021691357023865799452917760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (10462119495924385786397877862400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (261552987398109644659946946560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((2837097634071004756969069726804727491154649 : Int) * 10462119495924385786397877862400000000000000 - (-2122532602969983196963560627614804201149207 : Int) * 1021691357023865799452917760000000000000000) * (261552987398109644659946946560000000000000000 : Int) = (779360309396426797708170865752380342764320319 : Int) * 1021691357023865799452917760000000000000000 * 10462119495924385786397877862400000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.hi)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))))))) = N3.frac (779360309396426797708170865752380342764320319) (261552987398109644659946946560000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (1021691357023865799452917760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (2092423899184877157279575572480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (261552987398109644659946946560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((2837097636351623128811361473579851754518971 : Int) * 2092423899184877157279575572480000000000000 - (-424506534320739439827038138153409937489611 : Int) * 1021691357023865799452917760000000000000000) * (261552987398109644659946946560000000000000000 : Int) = (779360311696107950954088304505618291343057951 : Int) * 1021691357023865799452917760000000000000000 * 2092423899184877157279575572480000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.lo)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))))))) = N3.frac (779360311696107950954088304505618291343057951) (261552987398109644659946946560000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (261552987398109644659946946560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((779360309396426797708170865752380342764320319 : Int) * 83696955967395086291183022899200000000000000 - (-28339807542167261615214641286179735138552911 : Int) * 261552987398109644659946946560000000000000000) * (2092423899184877157279575572480000000000000000 : Int) = (6943377663725595922045732958173536120578385327 : Int) * 261552987398109644659946946560000000000000000 * 83696955967395086291183022899200000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.hi)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)))))) = N3.frac (6943377663725595922045732958173536120578385327) (2092423899184877157279575572480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (261552987398109644659946946560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (83696955967395086291183022899200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((779360311696107950954088304505618291343057951 : Int) * 83696955967395086291183022899200000000000000 - (-28339807544235828883436869595472851088552911 : Int) * 261552987398109644659946946560000000000000000) * (2092423899184877157279575572480000000000000000 : Int) = (6943377682174759329718628175931767607958286383 : Int) * 261552987398109644659946946560000000000000000 * 83696955967395086291183022899200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.lo)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)))))) = N3.frac (6943377682174759329718628175931767607958286383) (2092423899184877157279575572480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (421691387875 : Int) * (549755813888 : Int) = (421691387875 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G001082FS48.d.lo) = N3.frac (421691387875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (210845694359 : Int) * (274877906944 : Int) = (210845694359 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G001082FS48.d.hi) = N3.frac (210845694359) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((6943377663725595922045732958173536120578385327 : Int) * 274877906944 - (210845694359 : Int) * 2092423899184877157279575572480000000000000000) * (2092423899184877157279575572480000000000000000 : Int) = (5338379376224514423928859102018536120578385327 : Int) * 2092423899184877157279575572480000000000000000 * 274877906944 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.hi)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G001082FS48.d.hi)) = N3.frac (5338379376224514423928859102018536120578385327) (2092423899184877157279575572480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((6943377682174759329718628175931767607958286383 : Int) * 549755813888 - (421691387875 : Int) * 2092423899184877157279575572480000000000000000) * (2092423899184877157279575572480000000000000000 : Int) = (5338379397882217518591236323744267607958286383 : Int) * 2092423899184877157279575572480000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.lo)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G001082FS48.d.lo)) = N3.frac (5338379397882217518591236323744267607958286383) (2092423899184877157279575572480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G001082D.lo = N3.frac (5338379376224514423928859102018536120578385327) (2092423899184877157279575572480000000000000000) := by simp only [q11EdgeS005G001082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G001082D.hi = N3.frac (5338379397882217518591236323744267607958286383) (2092423899184877157279575572480000000000000000) := by simp only [q11EdgeS005G001082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (5338379376224514423928859102018536120578385327 : Int) * 2092423899184877157279575572480000000000000000 = (5338379376224514423928859102018536120578385327 : Int) * 2092423899184877157279575572480000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.hi)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G001082FS48.d.hi)) = q11EdgeS005G001082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (2092423899184877157279575572480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (5338379397882217518591236323744267607958286383 : Int) * 2092423899184877157279575572480000000000000000 = (5338379397882217518591236323744267607958286383 : Int) * 2092423899184877157279575572480000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E2.l.hi) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E2.a.lo)))) - (((q11EdgeS005G001082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * q11EdgeS005G001082E0.l.lo) + (q11EdgeS005G001082Yp * q11EdgeS005G001082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 0 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 5 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 6 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 7 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082PE.getD 8 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 0 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 1 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 2 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 4 dflt).l.hi) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G001082Xp * (q11EdgeS005G001082FE.getD 3 dflt).l.lo) + (q11EdgeS005G001082Yp * (q11EdgeS005G001082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G001082FS48.d.lo)) = q11EdgeS005G001082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G001082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G001082C q11LiteralS005G001082S = q11EdgeS005G001082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G001082C q11LiteralS005G001082S q11EdgeS005G001082X q11EdgeS005G001082Y q11EdgeS005G001082PE q11EdgeS005G001082FE q11EdgeS005G001082E0 q11EdgeS005G001082E2 q11LiteralS005G001082FS48 q11EdgeS005G001082W
    q11EdgeS005G001082X_exact q11EdgeS005G001082Y_exact q11EdgeS005G001082PE_exact q11EdgeS005G001082FE_exact q11EdgeS005G001082E0_exact q11EdgeS005G001082E2_exact q11LiteralS005G001082FS48_exact q11EdgeS005G001082WCore_exact
theorem q11EdgeS005G001082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G001082C q11LiteralS005G001082S = (q11EdgeS005G001082W, q11EdgeS005G001082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G001082C q11LiteralS005G001082S q11EdgeS005G001082X q11EdgeS005G001082Y q11EdgeS005G001082Xp q11EdgeS005G001082Yp q11EdgeS005G001082PE q11EdgeS005G001082FE q11EdgeS005G001082E0 q11EdgeS005G001082E2 q11LiteralS005G001082FS48 q11EdgeS005G001082W q11EdgeS005G001082D
    q11EdgeS005G001082X_exact q11EdgeS005G001082Y_exact q11EdgeS005G001082Xp_exact q11EdgeS005G001082Yp_exact q11EdgeS005G001082PE_exact q11EdgeS005G001082FE_exact q11EdgeS005G001082E0_exact q11EdgeS005G001082E2_exact q11LiteralS005G001082FS48_exact q11EdgeS005G001082WCore_exact q11EdgeS005G001082DCore_exact
def q11EdgeS005G001082TAtanMagnitude : Rat := ((722799253 : Rat) / 1000000000)
def q11EdgeS005G001082TAtanReduced : Rat := ((722799253 : Rat) / 1000000000)
def q11EdgeS005G001082TAtanRatio : Rat := ((-108802988 : Rat) / 6168397759)
def q11EdgeS005G001082TAtanDown : Rat := ((-9697019803 : Rat) / 549755813888)
def q11EdgeS005G001082TAtanUp : Rat := ((-19394039605 : Rat) / 1099511627776)
def q11EdgeS005G001082TAtanIndex : Nat := 3
theorem q11EdgeS005G001082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G001082T = q11EdgeS005G001082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G001082T = N3.frac (722799253) (1000000000) := by simp only [q11LiteralS005G001082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (722799253 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G001082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082TAtanMagnitude = N3.frac (722799253) (1000000000) := by simp only [q11EdgeS005G001082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (722799253 : Int) * 1000000000 = (722799253 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G001082T = q11EdgeS005G001082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G001082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082TAtanMagnitude = q11EdgeS005G001082TAtanReduced := by
  have hBridge1 : q11EdgeS005G001082TAtanMagnitude = N3.frac (722799253) (1000000000) := by simp only [q11EdgeS005G001082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G001082TAtanReduced = N3.frac (722799253) (1000000000) := by simp only [q11EdgeS005G001082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : (722799253 : Int) * 1 ≤ (1 : Int) * 1000000000 := by decide +kernel
  have hBridge7 : q11EdgeS005G001082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS005G001082TAtanMagnitude) = q11EdgeS005G001082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS005G001082TAtanMagnitude) = N3.frac (722799253) (1000000000) := hBridge8.trans hBridge1
  have hInt10 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (722799253 : Int) * 1000000000 = (722799253 : Int) * 1000000000 := by decide +kernel
  have hBridge13 : (q11AtanPArg082 q11EdgeS005G001082TAtanMagnitude) = q11EdgeS005G001082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G001082TAtanIndex_exact : atIdx q11EdgeS005G001082TAtanReduced = q11EdgeS005G001082TAtanIndex := by
  have hBridge1 : q11EdgeS005G001082TAtanReduced = N3.frac (722799253) (1000000000) := by simp only [q11EdgeS005G001082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt28 : (1 : Int) * 1000000000 ≤ (722799253 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 1000000000 ≤ (722799253 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1000000000 ≤ (722799253 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G001082TAtanIndex]
theorem q11EdgeS005G001082TAtanRatio_exact : (q11EdgeS005G001082TAtanReduced - (q11EdgeS005G001082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082TAtanReduced * ((q11EdgeS005G001082TAtanIndex : Rat) / 4)) = q11EdgeS005G001082TAtanRatio := by
  have hBridge1 : q11EdgeS005G001082TAtanReduced = N3.frac (722799253) (1000000000) := by simp only [q11EdgeS005G001082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G001082TAtanRatio = N3.frac (-108802988) (6168397759) := by simp only [q11EdgeS005G001082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G001082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G001082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G001082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G001082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((722799253 : Int) * 4 - (3 : Int) * 1000000000) * (1000000000 : Int) = (-27200747 : Int) * 1000000000 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G001082TAtanReduced - ((q11EdgeS005G001082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-27200747) (1000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (722799253 : Int) * (3 : Int) * (4000000000 : Int) = (2168397759 : Int) * 1000000000 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G001082TAtanReduced * ((q11EdgeS005G001082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (2168397759) (4000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4000000000 + (2168397759 : Int) * 1) * (4000000000 : Int) = (6168397759 : Int) * 1 * 4000000000 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G001082TAtanReduced * ((q11EdgeS005G001082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (6168397759) (4000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6168397759 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (6168397759 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-27200747 : Int) * 4000000000 * (6168397759 : Int) = (-108802988 : Int) * 1000000000 * (6168397759 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G001082TAtanReduced - ((q11EdgeS005G001082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082TAtanReduced * ((q11EdgeS005G001082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-108802988) (6168397759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (6168397759 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6168397759 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-108802988 : Int) * 6168397759 = (-108802988 : Int) * 6168397759 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082TAtanReduced - ((q11EdgeS005G001082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082TAtanReduced * ((q11EdgeS005G001082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082TAtanDown_exact : rdn q11EdgeS005G001082TAtanRatio = q11EdgeS005G001082TAtanDown := by
  have hBridge1 : q11EdgeS005G001082TAtanRatio = N3.frac (-108802988) (6168397759) := by simp only [q11EdgeS005G001082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (6168397759 : Nat) := by decide +kernel
  have hInt3 : (-19394039606 : Int) * 6168397759 ≤ (-108802988 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-108802988 : Int) * 1099511627776 < ((-19394039606 : Int)+1) * 6168397759 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G001082TAtanRatio * (1099511627776 : Rat)⌋ = (-19394039606 : Int) := N3.floor_mul (-19394039606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G001082TAtanRatio) = N3.frac (-19394039606) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-19394039606 : Int) * 549755813888 = (-9697019803 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G001082TAtanRatio) = q11EdgeS005G001082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G001082TAtanUp_exact : rup q11EdgeS005G001082TAtanRatio = q11EdgeS005G001082TAtanUp := by
  have hBridge1 : q11EdgeS005G001082TAtanRatio = N3.frac (-108802988) (6168397759) := by simp only [q11EdgeS005G001082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G001082TAtanRatio) = N3.frac (108802988) (6168397759) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-108802988) (6168397759))
  have hInt3 : 0 < (6168397759 : Nat) := by decide +kernel
  have hInt4 : (19394039605 : Int) * 6168397759 ≤ (108802988 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (108802988 : Int) * 1099511627776 < ((19394039605 : Int)+1) * 6168397759 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G001082TAtanRatio) * (1099511627776 : Rat)⌋ = (19394039605 : Int) := N3.floor_mul (19394039605 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G001082TAtanRatio) = N3.frac (-19394039605) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082TAtanUp = N3.frac (-19394039605) (1099511627776) := by simp only [q11EdgeS005G001082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-19394039605 : Int) * 1099511627776 = (-19394039605 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G001082TAtanRatio) = q11EdgeS005G001082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G001082TAtanH0 : Rat := ((8736882877554790204996526003649121726264155962878954779529199652667903366284102907886799346156947708171083286219910668637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G001082TAtanH1 : Rat := ((9635174169271694934600834182785038511878044932382830467276283586111806521017223863014374140131547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G001082TAtanH2 : Rat := ((19127390216830075891217826816303923578558379948444613462375097135172142637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G001082TAtanH3 : Rat := ((9040853637572571440103482124201354692779738154575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G001082TAtanH4 : Rat := ((3323699714202692263012703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G001082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082TAtanP1 : Rat := ((94032193059774158809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G001082TAtanP2 : Rat := ((8842053331630639478654026335323552298481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G001082TAtanP3 : Rat := ((831437665924711596212752171717517722911257300320420263469129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G001082TAtanP4 : Rat := ((78181907119400491367183580061655699264914410992958271738853395084122338114907361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G001082TAtanP5 : Rat := ((7351616184032798780679372962643225458490963802312112413580091160883842346559373699537539286737093049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G001082TAtanP6 : Rat := ((691288592318332326562198553923319966834912779978857108522333641791420171404611874899397123219279397025026044341936018641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G001082TAtanH6_exact : hsum (-q11EdgeS005G001082TAtanDown ^ 2) 6 0 = q11EdgeS005G001082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G001082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G001082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G001082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G001082TAtanH5_exact : hsum (-q11EdgeS005G001082TAtanDown ^ 2) 5 1 = q11EdgeS005G001082TAtanH5 := by
  have hBridge1 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (-94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-94032193059774158809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH6)) = q11EdgeS005G001082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G001082TAtanDown ^ 2) 5 0 q11EdgeS005G001082TAtanH6 q11EdgeS005G001082TAtanH5
    q11EdgeS005G001082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_9bf2a6cbc33f1377 : q11EdgeS005G001082TAtanH4 = N3.frac (3323699714202692263012703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanH4_exact : hsum (-q11EdgeS005G001082TAtanDown ^ 2) 4 2 = q11EdgeS005G001082TAtanH4 := by
  have hBridge1 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (-94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-94032193059774158809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-94032193059774158809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH5) = N3.frac (-94032193059774158809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-94032193059774158809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323699714202692263012703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH5)) = N3.frac (3323699714202692263012703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082TAtanH4 = N3.frac (3323699714202692263012703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9bf2a6cbc33f1377
  have hInt23 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (3323699714202692263012703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323699714202692263012703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH5)) = q11EdgeS005G001082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G001082TAtanDown ^ 2) 4 1 q11EdgeS005G001082TAtanH5 q11EdgeS005G001082TAtanH4
    q11EdgeS005G001082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_4fbed074e575ff59 : q11EdgeS005G001082TAtanH3 = N3.frac (9040853637572571440103482124201354692779738154575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanH3_exact : hsum (-q11EdgeS005G001082TAtanDown ^ 2) 3 3 = q11EdgeS005G001082TAtanH3 := by
  have hBridge1 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (-94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082TAtanH4 = N3.frac (3323699714202692263012703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9bf2a6cbc33f1377
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-94032193059774158809 : Int) * (3323699714202692263012703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-312534773198623754545396890092355905906350727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH4) = N3.frac (-312534773198623754545396890092355905906350727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-312534773198623754545396890092355905906350727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040853637572571440103482124201354692779738154575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH4)) = N3.frac (9040853637572571440103482124201354692779738154575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082TAtanH3 = N3.frac (9040853637572571440103482124201354692779738154575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4fbed074e575ff59
  have hInt23 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (9040853637572571440103482124201354692779738154575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040853637572571440103482124201354692779738154575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH4)) = q11EdgeS005G001082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G001082TAtanDown ^ 2) 3 2 q11EdgeS005G001082TAtanH4 q11EdgeS005G001082TAtanH3
    q11EdgeS005G001082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_a5635bb3f22323d5 : q11EdgeS005G001082TAtanH2 = N3.frac (19127390216830075891217826816303923578558379948444613462375097135172142637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanH2_exact : hsum (-q11EdgeS005G001082TAtanDown ^ 2) 2 4 = q11EdgeS005G001082TAtanH2 := by
  have hBridge1 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (-94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082TAtanH3 = N3.frac (9040853637572571440103482124201354692779738154575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4fbed074e575ff59
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-94032193059774158809 : Int) * (9040853637572571440103482124201354692779738154575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-850131294673385510263286785598195127218824482339613707084002639901175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH3) = N3.frac (-850131294673385510263286785598195127218824482339613707084002639901175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-850131294673385510263286785598195127218824482339613707084002639901175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127390216830075891217826816303923578558379948444613462375097135172142637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH3)) = N3.frac (19127390216830075891217826816303923578558379948444613462375097135172142637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082TAtanH2 = N3.frac (19127390216830075891217826816303923578558379948444613462375097135172142637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a5635bb3f22323d5
  have hInt23 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (19127390216830075891217826816303923578558379948444613462375097135172142637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127390216830075891217826816303923578558379948444613462375097135172142637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH3)) = q11EdgeS005G001082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G001082TAtanDown ^ 2) 2 3 q11EdgeS005G001082TAtanH3 q11EdgeS005G001082TAtanH2
    q11EdgeS005G001082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_2dbd3981c025ae63 : q11EdgeS005G001082TAtanH1 = N3.frac (9635174169271694934600834182785038511878044932382830467276283586111806521017223863014374140131547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanH1_exact : hsum (-q11EdgeS005G001082TAtanDown ^ 2) 1 5 = q11EdgeS005G001082TAtanH1 := by
  have hBridge1 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (-94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082TAtanH2 = N3.frac (19127390216830075891217826816303923578558379948444613462375097135172142637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a5635bb3f22323d5
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-94032193059774158809 : Int) * (19127390216830075891217826816303923578558379948444613462375097135172142637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1798590449598601204830155597120442677125861843474022133220542929848882407150493534536838039333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH2) = N3.frac (-1798590449598601204830155597120442677125861843474022133220542929848882407150493534536838039333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1798590449598601204830155597120442677125861843474022133220542929848882407150493534536838039333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635174169271694934600834182785038511878044932382830467276283586111806521017223863014374140131547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH2)) = N3.frac (9635174169271694934600834182785038511878044932382830467276283586111806521017223863014374140131547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082TAtanH1 = N3.frac (9635174169271694934600834182785038511878044932382830467276283586111806521017223863014374140131547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2dbd3981c025ae63
  have hInt23 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (9635174169271694934600834182785038511878044932382830467276283586111806521017223863014374140131547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635174169271694934600834182785038511878044932382830467276283586111806521017223863014374140131547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH2)) = q11EdgeS005G001082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G001082TAtanDown ^ 2) 1 4 q11EdgeS005G001082TAtanH2 q11EdgeS005G001082TAtanH1
    q11EdgeS005G001082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b5a9ce0fe69409bd : q11EdgeS005G001082TAtanH0 = N3.frac (8736882877554790204996526003649121726264155962878954779529199652667903366284102907886799346156947708171083286219910668637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanH0_exact : hsum (-q11EdgeS005G001082TAtanDown ^ 2) 0 6 = q11EdgeS005G001082TAtanH0 := by
  have hBridge1 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (-94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082TAtanH1 = N3.frac (9635174169271694934600834182785038511878044932382830467276283586111806521017223863014374140131547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2dbd3981c025ae63
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-94032193059774158809 : Int) * (9635174169271694934600834182785038511878044932382830467276283586111806521017223863014374140131547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-906016557649505118473928958726071150327017739462673555013892657627893763118517300428338526331184334194536910528847523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH1) = N3.frac (-906016557649505118473928958726071150327017739462673555013892657627893763118517300428338526331184334194536910528847523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-906016557649505118473928958726071150327017739462673555013892657627893763118517300428338526331184334194536910528847523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736882877554790204996526003649121726264155962878954779529199652667903366284102907886799346156947708171083286219910668637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH1)) = N3.frac (8736882877554790204996526003649121726264155962878954779529199652667903366284102907886799346156947708171083286219910668637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082TAtanH0 = N3.frac (8736882877554790204996526003649121726264155962878954779529199652667903366284102907886799346156947708171083286219910668637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5a9ce0fe69409bd
  have hInt23 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8736882877554790204996526003649121726264155962878954779529199652667903366284102907886799346156947708171083286219910668637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736882877554790204996526003649121726264155962878954779529199652667903366284102907886799346156947708171083286219910668637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G001082TAtanDown ^ 2)) * q11EdgeS005G001082TAtanH1)) = q11EdgeS005G001082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G001082TAtanDown ^ 2) 0 5 q11EdgeS005G001082TAtanH1 q11EdgeS005G001082TAtanH0
    q11EdgeS005G001082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G001082TAtanP0_exact : (q11EdgeS005G001082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G001082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_1b1841b6867504a5 : q11EdgeS005G001082TAtanP1 = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanP1_exact : (q11EdgeS005G001082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082TAtanP1 := by
  have hBridge1 : q11EdgeS005G001082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge9 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (94032193059774158809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G001082TAtanP0 * (q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G001082TAtanP1 = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b1841b6867504a5
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94032193059774158809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (94032193059774158809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082TAtanP0 * (q11EdgeS005G001082TAtanDown ^ 2)) = q11EdgeS005G001082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082TAtanDown ^ 2) 0 q11EdgeS005G001082TAtanP0 q11EdgeS005G001082TAtanP1 q11EdgeS005G001082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_a2f429dc6a53261c : q11EdgeS005G001082TAtanP2 = N3.frac (8842053331630639478654026335323552298481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanP2_exact : (q11EdgeS005G001082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082TAtanP2 := by
  have hBridge1 : q11EdgeS005G001082TAtanP1 = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b1841b6867504a5
  have hBridge2 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge9 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (94032193059774158809 : Int) * (94032193059774158809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8842053331630639478654026335323552298481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G001082TAtanP1 * (q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (8842053331630639478654026335323552298481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G001082TAtanP2 = N3.frac (8842053331630639478654026335323552298481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2f429dc6a53261c
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8842053331630639478654026335323552298481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8842053331630639478654026335323552298481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082TAtanP1 * (q11EdgeS005G001082TAtanDown ^ 2)) = q11EdgeS005G001082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082TAtanDown ^ 2) 1 q11EdgeS005G001082TAtanP1 q11EdgeS005G001082TAtanP2 q11EdgeS005G001082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_3fd9ae77291aa988 : q11EdgeS005G001082TAtanP3 = N3.frac (831437665924711596212752171717517722911257300320420263469129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanP3_exact : (q11EdgeS005G001082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082TAtanP3 := by
  have hBridge1 : q11EdgeS005G001082TAtanP2 = N3.frac (8842053331630639478654026335323552298481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2f429dc6a53261c
  have hBridge2 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge9 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (8842053331630639478654026335323552298481 : Int) * (94032193059774158809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (831437665924711596212752171717517722911257300320420263469129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G001082TAtanP2 * (q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (831437665924711596212752171717517722911257300320420263469129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G001082TAtanP3 = N3.frac (831437665924711596212752171717517722911257300320420263469129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fd9ae77291aa988
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (831437665924711596212752171717517722911257300320420263469129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (831437665924711596212752171717517722911257300320420263469129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082TAtanP2 * (q11EdgeS005G001082TAtanDown ^ 2)) = q11EdgeS005G001082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082TAtanDown ^ 2) 2 q11EdgeS005G001082TAtanP2 q11EdgeS005G001082TAtanP3 q11EdgeS005G001082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_03a64f0664366b22 : q11EdgeS005G001082TAtanP4 = N3.frac (78181907119400491367183580061655699264914410992958271738853395084122338114907361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanP4_exact : (q11EdgeS005G001082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082TAtanP4 := by
  have hBridge1 : q11EdgeS005G001082TAtanP3 = N3.frac (831437665924711596212752171717517722911257300320420263469129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fd9ae77291aa988
  have hBridge2 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge9 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (831437665924711596212752171717517722911257300320420263469129 : Int) * (94032193059774158809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (78181907119400491367183580061655699264914410992958271738853395084122338114907361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G001082TAtanP3 * (q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (78181907119400491367183580061655699264914410992958271738853395084122338114907361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G001082TAtanP4 = N3.frac (78181907119400491367183580061655699264914410992958271738853395084122338114907361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03a64f0664366b22
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78181907119400491367183580061655699264914410992958271738853395084122338114907361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (78181907119400491367183580061655699264914410992958271738853395084122338114907361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082TAtanP3 * (q11EdgeS005G001082TAtanDown ^ 2)) = q11EdgeS005G001082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082TAtanDown ^ 2) 3 q11EdgeS005G001082TAtanP3 q11EdgeS005G001082TAtanP4 q11EdgeS005G001082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_503049d14ade45f6 : q11EdgeS005G001082TAtanP5 = N3.frac (7351616184032798780679372962643225458490963802312112413580091160883842346559373699537539286737093049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanP5_exact : (q11EdgeS005G001082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082TAtanP5 := by
  have hBridge1 : q11EdgeS005G001082TAtanP4 = N3.frac (78181907119400491367183580061655699264914410992958271738853395084122338114907361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03a64f0664366b22
  have hBridge2 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge9 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (78181907119400491367183580061655699264914410992958271738853395084122338114907361 : Int) * (94032193059774158809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7351616184032798780679372962643225458490963802312112413580091160883842346559373699537539286737093049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G001082TAtanP4 * (q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (7351616184032798780679372962643225458490963802312112413580091160883842346559373699537539286737093049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G001082TAtanP5 = N3.frac (7351616184032798780679372962643225458490963802312112413580091160883842346559373699537539286737093049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_503049d14ade45f6
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7351616184032798780679372962643225458490963802312112413580091160883842346559373699537539286737093049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7351616184032798780679372962643225458490963802312112413580091160883842346559373699537539286737093049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082TAtanP4 * (q11EdgeS005G001082TAtanDown ^ 2)) = q11EdgeS005G001082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082TAtanDown ^ 2) 4 q11EdgeS005G001082TAtanP4 q11EdgeS005G001082TAtanP5 q11EdgeS005G001082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6c41711c6af0a3e : q11EdgeS005G001082TAtanP6 = N3.frac (691288592318332326562198553923319966834912779978857108522333641791420171404611874899397123219279397025026044341936018641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanP6_exact : (q11EdgeS005G001082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082TAtanP6 := by
  have hBridge1 : q11EdgeS005G001082TAtanP5 = N3.frac (7351616184032798780679372962643225458490963802312112413580091160883842346559373699537539286737093049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_503049d14ade45f6
  have hBridge2 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-9697019803 : Int) * (-9697019803 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94032193059774158809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G001082TAtanDown ^ 2) = (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanDown) := pow_two q11EdgeS005G001082TAtanDown
  have hBridge9 : (q11EdgeS005G001082TAtanDown ^ 2) = N3.frac (94032193059774158809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (7351616184032798780679372962643225458490963802312112413580091160883842346559373699537539286737093049 : Int) * (94032193059774158809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (691288592318332326562198553923319966834912779978857108522333641791420171404611874899397123219279397025026044341936018641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G001082TAtanP5 * (q11EdgeS005G001082TAtanDown ^ 2)) = N3.frac (691288592318332326562198553923319966834912779978857108522333641791420171404611874899397123219279397025026044341936018641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G001082TAtanP6 = N3.frac (691288592318332326562198553923319966834912779978857108522333641791420171404611874899397123219279397025026044341936018641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f6c41711c6af0a3e
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (691288592318332326562198553923319966834912779978857108522333641791420171404611874899397123219279397025026044341936018641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (691288592318332326562198553923319966834912779978857108522333641791420171404611874899397123219279397025026044341936018641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082TAtanP5 * (q11EdgeS005G001082TAtanDown ^ 2)) = q11EdgeS005G001082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082TAtanDown ^ 2) 5 q11EdgeS005G001082TAtanP5 q11EdgeS005G001082TAtanP6 q11EdgeS005G001082TAtanP5_exact hBridge19
def q11EdgeS005G001082TAtanSeries : QI := ⟨((-332872417742751351505137607088691483448208399300796811890055255521697246801996883729966476189057347032186849463467112136665092578228140465536928540446437987 : Rat) / (45045 * 2 ^ 507)), ((-332872417725585926279385113429249213131635756159653817414897755625152477983359014037091599794372939790489557517604165164036875991712715834126731439346535837 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G001082TAtanShifted : QI := ⟨((1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G001082TAtanPositive : QI := ⟨((1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G001082TAtanValue : QI := ⟨((172036230739 : Rat) / 274877906944), ((344072461479 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_273f8f35c812e265 : q11EdgeS005G001082TAtanSeries.lo = N3.frac (-332872417742751351505137607088691483448208399300796811890055255521697246801996883729966476189057347032186849463467112136665092578228140465536928540446437987) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_39be621f6bde4010 : q11EdgeS005G001082TAtanSeries.hi = N3.frac (-332872417725585926279385113429249213131635756159653817414897755625152477983359014037091599794372939790489557517604165164036875991712715834126731439346535837) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G001082TAtanSeries_exact : atser q11EdgeS005G001082TAtanRatio = q11EdgeS005G001082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G001082TAtanRatio q11EdgeS005G001082TAtanDown q11EdgeS005G001082TAtanUp q11EdgeS005G001082TAtanH0 q11EdgeS005G001082TAtanP6 q11EdgeS005G001082TAtanSeries
    q11EdgeS005G001082TAtanDown_exact q11EdgeS005G001082TAtanUp_exact q11EdgeS005G001082TAtanH0_exact q11EdgeS005G001082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G001082TAtanSeries.lo = N3.frac (-332872417742751351505137607088691483448208399300796811890055255521697246801996883729966476189057347032186849463467112136665092578228140465536928540446437987) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_273f8f35c812e265
      have hBridge3 : q11EdgeS005G001082TAtanSeries.hi = N3.frac (-332872417725585926279385113429249213131635756159653817414897755625152477983359014037091599794372939790489557517604165164036875991712715834126731439346535837) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39be621f6bde4010
      have hBridge4 : q11EdgeS005G001082TAtanDown = N3.frac (-9697019803) (549755813888) := by simp only [q11EdgeS005G001082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G001082TAtanUp = N3.frac (-19394039605) (1099511627776) := by simp only [q11EdgeS005G001082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G001082TAtanH0 = N3.frac (8736882877554790204996526003649121726264155962878954779529199652667903366284102907886799346156947708171083286219910668637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5a9ce0fe69409bd
      have hBridge7 : q11EdgeS005G001082TAtanP6 = N3.frac (691288592318332326562198553923319966834912779978857108522333641791420171404611874899397123219279397025026044341936018641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f6c41711c6af0a3e
      have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-9697019803 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
      have hBridge11 : q11EdgeS005G001082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G001082TAtanDown) = N3.frac (9697019803) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9697019803) (549755813888))
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt16 : (-9697019803 : Int) * (8736882877554790204996526003649121726264155962878954779529199652667903366284102907886799346156947708171083286219910668637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-84721726280140424835361742203589983643141065581117757389036148048661380725347308421868178141971373872170459538436790766663960018511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanH0) = N3.frac (-84721726280140424835361742203589983643141065581117757389036148048661380725347308421868178141971373872170459538436790766663960018511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (9697019803 : Int) * (691288592318332326562198553923319966834912779978857108522333641791420171404611874899397123219279397025026044341936018641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6703439169298862250608702288612397061903452459232759302648389392224509797604175676428412536618583424341576838574509676120754147723 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G001082TAtanDown) * q11EdgeS005G001082TAtanP6) = N3.frac (6703439169298862250608702288612397061903452459232759302648389392224509797604175676428412536618583424341576838574509676120754147723) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (6703439169298862250608702288612397061903452459232759302648389392224509797604175676428412536618583424341576838574509676120754147723 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6703439169298862250608702288612397061903452459232759302648389392224509797604175676428412536618583424341576838574509676120754147723 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G001082TAtanDown) * q11EdgeS005G001082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (6703439169298862250608702288612397061903452459232759302648389392224509797604175676428412536618583424341576838574509676120754147723) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt34 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt36 : ((-84721726280140424835361742203589983643141065581117757389036148048661380725347308421868178141971373872170459538436790766663960018511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6703439169298862250608702288612397061903452459232759302648389392224509797604175676428412536618583424341576838574509676120754147723 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-332872417742751351505137607088691483448208399300796811890055255521697246801996883729966476189057347032186849463467112136665092578228140465536928540446437987 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanH0) - (((-q11EdgeS005G001082TAtanDown) * q11EdgeS005G001082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-332872417742751351505137607088691483448208399300796811890055255521697246801996883729966476189057347032186849463467112136665092578228140465536928540446437987) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt39 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt41 : ((-84721726280140424835361742203589983643141065581117757389036148048661380725347308421868178141971373872170459538436790766663960018511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6703439169298862250608702288612397061903452459232759302648389392224509797604175676428412536618583424341576838574509676120754147723 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-332872417742751351505091152255248242332811680993936727978416264596154763780029530391478360336159950094749200564588345353534405450736819113481411714202717597 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanH0) + (((-q11EdgeS005G001082TAtanDown) * q11EdgeS005G001082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-332872417742751351505091152255248242332811680993936727978416264596154763780029530391478360336159950094749200564588345353534405450736819113481411714202717597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-19394039605 : Int) * 549755813888 - (-9697019803 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have hBridge47 : (q11EdgeS005G001082TAtanUp - q11EdgeS005G001082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt51 : ((-332872417742751351505091152255248242332811680993936727978416264596154763780029530391478360336159950094749200564588345353534405450736819113481411714202717597 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-332872417725585926279385113429249213131635756159653817414897755625152477983359014037091599794372939790489557517604165164036875991712715834126731439346535837 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanH0) + (((-q11EdgeS005G001082TAtanDown) * q11EdgeS005G001082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G001082TAtanUp - q11EdgeS005G001082TAtanDown)) = N3.frac (-332872417725585926279385113429249213131635756159653817414897755625152477983359014037091599794372939790489557517604165164036875991712715834126731439346535837) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt55 : (-332872417742751351505137607088691483448208399300796811890055255521697246801996883729966476189057347032186849463467112136665092578228140465536928540446437987 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-332872417742751351505137607088691483448208399300796811890055255521697246801996883729966476189057347032186849463467112136665092578228140465536928540446437987 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanH0) - (((-q11EdgeS005G001082TAtanDown) * q11EdgeS005G001082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G001082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt59 : (-332872417725585926279385113429249213131635756159653817414897755625152477983359014037091599794372939790489557517604165164036875991712715834126731439346535837 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-332872417725585926279385113429249213131635756159653817414897755625152477983359014037091599794372939790489557517604165164036875991712715834126731439346535837 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G001082TAtanDown * q11EdgeS005G001082TAtanH0) + (((-q11EdgeS005G001082TAtanDown) * q11EdgeS005G001082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G001082TAtanUp - q11EdgeS005G001082TAtanDown)) = q11EdgeS005G001082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_85ec0a83e8405736 : q11EdgeS005G001082TAtanShifted.lo = N3.frac (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_5d3fe15f0e762c81 : q11EdgeS005G001082TAtanShifted.hi = N3.frac (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G001082TAtanShifted_exact : atanS q11EdgeS005G001082TAtanReduced = q11EdgeS005G001082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G001082TAtanReduced q11EdgeS005G001082TAtanRatio q11EdgeS005G001082TAtanIndex q11EdgeS005G001082TAtanSeries q11EdgeS005G001082TAtanShifted
    q11EdgeS005G001082TAtanIndex_exact q11EdgeS005G001082TAtanRatio_exact q11EdgeS005G001082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G001082TAtanShifted.lo = N3.frac (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85ec0a83e8405736
      have hBridge3 : q11EdgeS005G001082TAtanShifted.hi = N3.frac (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d3fe15f0e762c81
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
      have hBridge22 : q11EdgeS005G001082TAtanSeries.lo = N3.frac (-332872417742751351505137607088691483448208399300796811890055255521697246801996883729966476189057347032186849463467112136665092578228140465536928540446437987) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_273f8f35c812e265
      have hBridge23 : q11EdgeS005G001082TAtanSeries.hi = N3.frac (-332872417725585926279385113429249213131635756159653817414897755625152477983359014037091599794372939790489557517604165164036875991712715834126731439346535837) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39be621f6bde4010
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-332872417742751351505137607088691483448208399300796811890055255521697246801996883729966476189057347032186849463467112136665092578228140465536928540446437987 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677 : Int) * 500000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G001082TAtanSeries.lo) = N3.frac (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-332872417725585926279385113429249213131635756159653817414897755625152477983359014037091599794372939790489557517604165164036875991712715834126731439346535837 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G001082TAtanSeries.hi) = N3.frac (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G001082TAtanSeries.lo) = q11EdgeS005G001082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G001082TAtanSeries.hi) = q11EdgeS005G001082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G001082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_7534b48a057bb7ca : q11EdgeS005G001082TAtanPositive.lo = N3.frac (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e790ce269586dd5 : q11EdgeS005G001082TAtanPositive.hi = N3.frac (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G001082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082TAtanPositive_exact : atanP q11EdgeS005G001082TAtanMagnitude = q11EdgeS005G001082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082TAtanMagnitude q11EdgeS005G001082TAtanReduced q11EdgeS005G001082TAtanShifted q11EdgeS005G001082TAtanPositive q11EdgeS005G001082TAtanReduced_exact q11EdgeS005G001082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G001082TAtanMagnitude = N3.frac (722799253) (1000000000) := by simp only [q11EdgeS005G001082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082TAtanShifted.lo = N3.frac (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85ec0a83e8405736
  have hBridge3 : q11EdgeS005G001082TAtanShifted.hi = N3.frac (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d3fe15f0e762c81
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (722799253 : Int) * 1 ≤ (1 : Int) * 1000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082TAtanPositive.lo = N3.frac (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7534b48a057bb7ca
  have hBridge10 : q11EdgeS005G001082TAtanPositive.hi = N3.frac (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e790ce269586dd5
  have hInt11 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS005G001082TAtanShifted.lo = q11EdgeS005G001082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt17 : (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS005G001082TAtanShifted.hi = q11EdgeS005G001082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS005G001082TAtanValue_exact : atanI q11LiteralS005G001082T = q11EdgeS005G001082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G001082T q11EdgeS005G001082TAtanMagnitude q11EdgeS005G001082TAtanPositive q11EdgeS005G001082TAtanValue q11EdgeS005G001082TAtanMagnitude_exact q11EdgeS005G001082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G001082T = N3.frac (722799253) (1000000000) := by simp only [q11LiteralS005G001082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082TAtanPositive.lo = N3.frac (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7534b48a057bb7ca
  have hBridge3 : q11EdgeS005G001082TAtanPositive.hi = N3.frac (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e790ce269586dd5
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (722799253 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G001082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (688144922956 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 608841699222345915524154953754808083261890463283006396091311784187611235897165089875380435065787698942969267623969092948027763298928132101698201268117889764621507574628352 rfl
  have hInt11 : (1126508733697535263589296488142597267393253204254595980866718070034882816303597915400351203028337691877471921220584884057287294337030342634787808981236155018042676501649677 : Int) * 1099511627776 < ((688144922956 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1191083592924647621276920850610416572641413259422192010186457498965347099784580092311105176614148247820479105014287052054538048726333190287061363249258110235378492425371647 rfl
  have hBridge12 : (rdn q11EdgeS005G001082TAtanPositive.lo) = N3.frac (688144922956) 1099511627776 := root129_rdn_cert (688144922956 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((688144922958 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 608841701206255845711146166849333230360879085876254014773188481775366267044698419987497992127158185809048854208068230506088974706030516937694048246021231232610485170864127 rfl
  have hInt15 : (1126508733699172286107895624332136750393533574181766132821659068678752028459822075759866282602220998724401572034011087987737973447976115319498531102494118800720437531010803 : Int) * 1099511627776 ≤ (688144922958 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1191083590940737691089929637515891425542424636828944391504580801377592068637046762198987619552777760954399518430187914496476837319230805451065516271354768767389514829135872 rfl
  have hBridge16 : (rup q11EdgeS005G001082TAtanPositive.hi) = N3.frac (688144922958) 1099511627776 := root129_rup_cert (688144922958 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G001082TAtanValue.lo = N3.frac (172036230739) (274877906944) := by simp only [q11EdgeS005G001082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G001082TAtanValue.hi = N3.frac (344072461479) (549755813888) := by simp only [q11EdgeS005G001082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (688144922956 : Int) * 274877906944 = (172036230739 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G001082TAtanPositive.lo) = q11EdgeS005G001082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (688144922958 : Int) * 549755813888 = (344072461479 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G001082TAtanPositive.hi) = q11EdgeS005G001082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G001082T : QI := ⟨((172036230739 : Rat) / 137438953472), ((344072461479 : Rat) / 274877906944)⟩
theorem q11EdgeS005G001082T_exact : smul 2 (atanI q11LiteralS005G001082T) = q11EdgeS005G001082T := by
  exact q11TFromAtan082_exact q11LiteralS005G001082T q11EdgeS005G001082TAtanValue q11EdgeS005G001082T q11EdgeS005G001082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G001082TAtanValue.lo = N3.frac (172036230739) (274877906944) := by simp only [q11EdgeS005G001082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G001082TAtanValue.hi = N3.frac (344072461479) (549755813888) := by simp only [q11EdgeS005G001082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G001082T.lo = N3.frac (172036230739) (137438953472) := by simp only [q11EdgeS005G001082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G001082T.hi = N3.frac (344072461479) (274877906944) := by simp only [q11EdgeS005G001082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (172036230739 : Int) * (137438953472 : Int) = (172036230739 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G001082TAtanValue.lo) = N3.frac (172036230739) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (172036230739 : Int) * 137438953472 = (172036230739 : Int) * 137438953472 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G001082TAtanValue.lo) = q11EdgeS005G001082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (344072461479 : Int) * (274877906944 : Int) = (344072461479 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G001082TAtanValue.hi) = N3.frac (344072461479) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (344072461479 : Int) * 274877906944 = (344072461479 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G001082TAtanValue.hi) = q11EdgeS005G001082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
