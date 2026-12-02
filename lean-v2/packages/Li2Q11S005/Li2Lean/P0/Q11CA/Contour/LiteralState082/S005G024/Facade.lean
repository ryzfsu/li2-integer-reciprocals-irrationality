/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.Edges08_08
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

def q11EdgeS005G024082PE : List EV := [q11EdgeS005G024082P00, q11EdgeS005G024082P01, q11EdgeS005G024082P02, q11EdgeS005G024082P03, q11EdgeS005G024082P04, q11EdgeS005G024082P05, q11EdgeS005G024082P06, q11EdgeS005G024082P07, q11EdgeS005G024082P08]
def q11EdgeS005G024082FE : List EV := [q11EdgeS005G024082F00, q11EdgeS005G024082F01, q11EdgeS005G024082F02, q11EdgeS005G024082F03, q11EdgeS005G024082F04]
theorem q11EdgeS005G024082PE_exact : q11PEdges q11EdgeS005G024082X q11EdgeS005G024082Y = q11EdgeS005G024082PE := by
  change [edge (q11EdgeS005G024082X - pinnedEdge 0) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X - pinnedEdge 1) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X - pinnedEdge 2) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X - pinnedEdge 3) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X - pinnedEdge 4) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X - pinnedEdge 5) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X - pinnedEdge 6) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X - pinnedEdge 7) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X - pinnedEdge 8) q11EdgeS005G024082Y] = q11EdgeS005G024082PE
  rw [q11EdgeS005G024082P00_exact, q11EdgeS005G024082P01_exact, q11EdgeS005G024082P02_exact, q11EdgeS005G024082P03_exact, q11EdgeS005G024082P04_exact, q11EdgeS005G024082P05_exact, q11EdgeS005G024082P06_exact, q11EdgeS005G024082P07_exact, q11EdgeS005G024082P08_exact]
  rfl
theorem q11EdgeS005G024082FE_exact : q11FEdges q11EdgeS005G024082X q11EdgeS005G024082Y = q11EdgeS005G024082FE := by
  change [edge (q11EdgeS005G024082X + frequencyEdge 0) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X + frequencyEdge 1) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X + frequencyEdge 2) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X + frequencyEdge 3) q11EdgeS005G024082Y, edge (q11EdgeS005G024082X + frequencyEdge 4) q11EdgeS005G024082Y] = q11EdgeS005G024082FE
  rw [q11EdgeS005G024082F00_exact, q11EdgeS005G024082F01_exact, q11EdgeS005G024082F02_exact, q11EdgeS005G024082F03_exact, q11EdgeS005G024082F04_exact]
  rfl
def q11EdgeS005G024082W : QI := ⟨((-33035918460674574874799292216435818764770771798397 : Rat) / 14259722225616577916436480000000000000000000000000), ((-16914390246725443740940927946635531282940983162049441 : Rat) / 7300977779515687893215477760000000000000000000000000)⟩
def q11EdgeS005G024082D : QI := ⟨((52998258516177792153713522234833279944931822713 : Rat) / 19936536656597505073740397936640000000000000000), ((52998258576868579467228591493342482538639606777 : Rat) / 19936536656597505073740397936640000000000000000)⟩
theorem q11EdgeS005G024082WCore_exact : q11WIcore q11EdgeS005G024082X q11EdgeS005G024082PE q11EdgeS005G024082FE q11EdgeS005G024082E0 q11EdgeS005G024082E2 q11LiteralS005G024082FS48 = q11EdgeS005G024082W := by
  exact q11WICore082_exact q11EdgeS005G024082X q11EdgeS005G024082PE q11EdgeS005G024082FE q11EdgeS005G024082E0 q11EdgeS005G024082E2 q11LiteralS005G024082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G024082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G024082X = (Li2Lean.P0.Q11Data.N3.frac (7336094791952489209369) (36264348921754399405000)) := by unfold q11EdgeS005G024082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G024082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6181952453) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (12363904909) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G024082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21691474815) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (21691474817) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G024082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (34954905417) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (69909810895) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G024082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (44659104807) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (89318209617) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G024082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24933431919) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (99733727679) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G024082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (100007235533) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (100007235537) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G024082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22393299345) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (44786598693) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G024082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17070496577) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (17070496589) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G024082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (36254949349) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (36254949353) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G024082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-98515852439) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-98515852435) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G024082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (146474145021) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (146474145023) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G024082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1220998896011) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (76312431001) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G024082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2529381110867) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2529381110873) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G024082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4124602281879) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4124602282885) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G024082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-25088764943) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-50177529879) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G024082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-361365143303) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-180682571649) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G024082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-307329744043) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-76832435989) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G024082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((6181952453 : Int) * (1099511627776) - (36254949353) * (549755813888)) * (1099511627776) = (-23891044447) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (6181952453) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (36254949353) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-23891044447) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((12363904909 : Int) * (1099511627776) - (36254949349) * (1099511627776)) * (137438953472) = (-2986380555) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (12363904909) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (36254949349) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2986380555) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-23891044447) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-2986380555) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-25088764943 : Int) * (549755813888) - (-180682571649) * (549755813888)) * (274877906944) = (77796903353) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-25088764943) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-180682571649) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (77796903353) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-50177529879 : Int) * (1099511627776) - (-361365143303) * (1099511627776)) * (68719476736) = (19449225839) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-50177529879) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-361365143303) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (19449225839) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082E0.g q11EdgeS005G024082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (77796903353) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (19449225839) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-23891044447 : Int) * (274877906944) + (77796903353) * (1099511627776)) * (1099511627776) = (287296568965) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-23891044447) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (77796903353) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (287296568965) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-2986380555 : Int) * (68719476736) + (19449225839) * (137438953472)) * (137438953472) = (35912071123) * (137438953472) * (68719476736) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-2986380555) (137438953472)) + (Li2Lean.P0.Q11Data.N3.frac (19449225839) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (35912071123) (137438953472)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082E0.g q11EdgeS005G024082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (287296568965) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (35912071123) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (19012962967488770555248640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((7336094791952489209369 : Int) * (1257187716482548928405104471)) * (19012962967488770555248640000000000000000000000000) = (9222848259394269770176200406016346704726636988799) * (36264348921754399405000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (7336094791952489209369) (36264348921754399405000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9222848259394269770176200406016346704726636988799) (19012962967488770555248640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (2376620370936096319406080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((7336094791952489209369 : Int) * (157148464642155793327314923)) * (2376620370936096319406080000000000000000000000000) = (1152856033024649011279546787730923249839945113587) * (36264348921754399405000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (7336094791952489209369) (36264348921754399405000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1152856033024649011279546787730923249839945113587) (2376620370936096319406080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (36264348921754399405000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (36264348921754399405000) ≤ (7336094791952489209369) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7336094791952489209369) (36264348921754399405000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G024082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9222848259394269770176200406016346704726636988799) (19012962967488770555248640000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1152856033024649011279546787730923249839945113587) (2376620370936096319406080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0109 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-98515852439 : Int) * (1099511627776) - (-50177529879) * (1099511627776)) * (8589934592) = (-377643145) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-98515852439) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-50177529879) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-377643145) (8589934592)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-98515852435 : Int) * (549755813888) - (-25088764943) * (1099511627776)) * (1099511627776) = (-48338322549) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-98515852435) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-25088764943) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-48338322549) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F00.g q11EdgeS005G024082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-377643145) (8589934592)), (Li2Lean.P0.Q11Data.N3.frac (-48338322549) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (19012962967488770555248640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (19012962967488770555248640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((9222848259394269770176200406016346704726636988799 : Int) * (8589934592) + (-377643145) * (19012962967488770555248640000000000000000000000000)) * (19012962967488770555248640000000000000000000000000) = (8386972845686463965190218428172108423476636988799) * (19012962967488770555248640000000000000000000000000) * (8589934592) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (9222848259394269770176200406016346704726636988799) (19012962967488770555248640000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-377643145) (8589934592)) = (Li2Lean.P0.Q11Data.N3.frac (8386972845686463965190218428172108423476636988799) (19012962967488770555248640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (2376620370936096319406080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (1188310185468048159703040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1152856033024649011279546787730923249839945113587 : Int) * (1099511627776) + (-48338322549) * (2376620370936096319406080000000000000000000000000)) * (1188310185468048159703040000000000000000000000000) = (524185803167475022823355470792140044033131736481) * (2376620370936096319406080000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1152856033024649011279546787730923249839945113587) (2376620370936096319406080000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-48338322549) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (524185803167475022823355470792140044033131736481) (1188310185468048159703040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G024082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F00.g q11EdgeS005G024082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8386972845686463965190218428172108423476636988799) (19012962967488770555248640000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (524185803167475022823355470792140044033131736481) (1188310185468048159703040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (19012962967488770555248640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (19012962967488770555248640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((8386972845686463965190218428172108423476636988799 : Int) * (2000000000000000000000) + (1693147180559945309417) * (19012962967488770555248640000000000000000000000000)) * (19012962967488770555248640000000000000000000000000) = (24482845166933595454715584005605517732560858428799) * (19012962967488770555248640000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (8386972845686463965190218428172108423476636988799) (19012962967488770555248640000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24482845166933595454715584005605517732560858428799) (19012962967488770555248640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (1188310185468048159703040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (1188310185468048159703040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((524185803167475022823355470792140044033131736481 : Int) * (1000000000000000000000) + (846573590279972654709) * (1188310185468048159703040000000000000000000000000)) * (1188310185468048159703040000000000000000000000000) = (1530177823245420740919284974474462149930747096481) * (1188310185468048159703040000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (524185803167475022823355470792140044033131736481) (1188310185468048159703040000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1530177823245420740919284974474462149930747096481) (1188310185468048159703040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G024082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F00.g q11EdgeS005G024082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24482845166933595454715584005605517732560858428799) (19012962967488770555248640000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1530177823245420740919284974474462149930747096481) (1188310185468048159703040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((6181952453 : Int) * (549755813888) - (21691474817) * (549755813888)) * (137438953472) = (-3877380591) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (6181952453) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (21691474817) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3877380591) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((12363904909 : Int) * (549755813888) - (21691474815) * (1099511627776)) * (1099511627776) = (-31019044721) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (12363904909) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (21691474815) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-31019044721) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3877380591) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-31019044721) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-3877380591)) * (4294967296000000000000) = (-9047221379) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-3877380591) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-9047221379) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-31019044721)) * (103079215104000000000000) = (-217133313047) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-31019044721) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-217133313047) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9047221379) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-217133313047) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0221 : ((21691474815 : Int) * (1099511627776) - (69909810895) * (549755813888)) * (1099511627776) = (-26526861265) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (21691474815) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (69909810895) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-26526861265) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((21691474817 : Int) * (549755813888) - (34954905417) * (549755813888)) * (68719476736) = (-1657928825) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (21691474817) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (34954905417) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-1657928825) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-26526861265) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1657928825) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-26526861265)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-26526861265) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-1657928825)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-1657928825) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((34954905417 : Int) * (1099511627776) - (89318209617) * (549755813888)) * (1099511627776) = (-19408398783) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (34954905417) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (89318209617) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-19408398783) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((69909810895 : Int) * (549755813888) - (44659104807) * (1099511627776)) * (1099511627776) = (-19408398719) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (69909810895) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (44659104807) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-19408398719) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-19408398783) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-19408398719) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-19408398783)) * (5497558138880000000000) = (-27871148052586630033) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-19408398783) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-27871148052586630033) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-19408398719)) * (16492674416640000000000) = (-83613443882041089907) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-19408398719) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-83613443882041089907) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-27871148052586630033) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (-83613443882041089907) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((44659104807 : Int) * (1099511627776) - (99733727679) * (549755813888)) * (1099511627776) = (-10415518065) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (44659104807) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (99733727679) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-10415518065) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((89318209617 : Int) * (274877906944) - (24933431919) * (1099511627776)) * (1099511627776) = (-10415518059) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (89318209617) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (24933431919) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-10415518059) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-10415518065) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-10415518059) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-10415518065)) * (27487790694400000000000) = (-143691886269484317759) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-10415518065) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-143691886269484317759) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-10415518059)) * (137438953472000000000000) = (-718459430933543319737) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-10415518059) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-718459430933543319737) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-143691886269484317759) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-718459430933543319737) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0377 : ((24933431919 : Int) * (1099511627776) - (100007235537) * (274877906944)) * (1099511627776) = (-273507861) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (24933431919) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (100007235537) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-273507861) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((99733727679 : Int) * (1099511627776) - (100007235533) * (1099511627776)) * (549755813888) = (-136753927) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (99733727679) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (100007235533) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-136753927) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-273507861) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-136753927) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-273507861)) * (2748779069440000000000) = (-475637813638514219) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-273507861) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-475637813638514219) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-136753927)) * (4123168604160000000000) = (-713456702197977899) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-136753927) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-713456702197977899) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-475637813638514219) (2748779069440000000000)), (Li2Lean.P0.Q11Data.N3.frac (-713456702197977899) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((100007235533 : Int) * (549755813888) - (44786598693) * (1099511627776)) * (1099511627776) = (10434038147) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (100007235533) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (44786598693) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10434038147) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((100007235537 : Int) * (274877906944) - (22393299345) * (1099511627776)) * (1099511627776) = (10434038157) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (100007235537) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (22393299345) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (10434038157) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10434038147) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (10434038157) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (10434038147)) * (103079215104000000000000) = (839050063354073303057) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10434038147) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (839050063354073303057) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (10434038157)) * (34359738368000000000000) = (279683354719406772789) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10434038157) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (279683354719406772789) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (839050063354073303057) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (279683354719406772789) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((22393299345 : Int) * (274877906944) - (17070496589) * (274877906944)) * (68719476736) = (1330700689) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (22393299345) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (17070496589) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1330700689) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((44786598693 : Int) * (274877906944) - (17070496577) * (549755813888)) * (549755813888) = (10645605539) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (44786598693) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (17070496577) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (10645605539) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1330700689) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (10645605539) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (1330700689)) * (6442450944000000000000) = (124753189592419299311) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1330700689) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (124753189592419299311) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (10645605539)) * (51539607552000000000000) = (998025519270604394461) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10645605539) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (998025519270604394461) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (124753189592419299311) (6442450944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (998025519270604394461) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((17070496577 : Int) * (1099511627776) - (36254949353) * (274877906944)) * (1099511627776) = (32027036955) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (17070496577) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (36254949353) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (32027036955) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((17070496589 : Int) * (1099511627776) - (36254949349) * (274877906944)) * (1099511627776) = (32027037007) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (17070496589) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (36254949349) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (32027037007) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P07.g q11EdgeS005G024082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (32027036955) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (32027037007) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (32027036955)) * (6871947673600000000000) = (200168980966614864203) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (32027036955) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (200168980966614864203) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (32027037007)) * (103079215104000000000000) = (3002534719374222962993) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (32027037007) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3002534719374222962993) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P07.g q11EdgeS005G024082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (200168980966614864203) (6871947673600000000000)), (Li2Lean.P0.Q11Data.N3.frac (3002534719374222962993) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((146474145021 : Int) * (1099511627776) - (-98515852435) * (549755813888)) * (1099511627776) = (391464142477) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (146474145021) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-98515852435) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (391464142477) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((146474145023 : Int) * (1099511627776) - (-98515852439) * (549755813888)) * (1099511627776) = (391464142485) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (146474145023) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-98515852439) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (391464142485) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (391464142477) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (391464142485) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (391464142477)) * (206158430208000000000000) = (57118196679304676479307) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (391464142477) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (57118196679304676479307) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (391464142485)) * (13743895347200000000000) = (3807879778698129973709) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (391464142485) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3807879778698129973709) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57118196679304676479307) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3807879778698129973709) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((1220998896011 : Int) * (549755813888) - (146474145023) * (1099511627776)) * (1099511627776) = (928050605965) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1220998896011) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (146474145023) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (928050605965) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((76312431001 : Int) * (549755813888) - (146474145021) * (68719476736)) * (549755813888) = (464025302987) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (76312431001) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (146474145021) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (464025302987) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F02.g q11EdgeS005G024082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (928050605965) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (464025302987) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (65970697666560000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (928050605965)) * (65970697666560000000000) = (12103240204446505744133) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (928050605965) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12103240204446505744133) (65970697666560000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (464025302987)) * (164926744166400000000000) = (30258100511409699764447) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (464025302987) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (30258100511409699764447) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F02.g q11EdgeS005G024082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12103240204446505744133) (65970697666560000000000)), (Li2Lean.P0.Q11Data.N3.frac (30258100511409699764447) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0663 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((2529381110867 : Int) * (68719476736) - (76312431001) * (1099511627776)) * (1099511627776) = (1308382214851) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2529381110867) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (76312431001) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (1308382214851) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((2529381110873 : Int) * (1099511627776) - (1220998896011) * (1099511627776)) * (549755813888) = (654191107431) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (2529381110873) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1220998896011) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (654191107431) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F03.g q11EdgeS005G024082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1308382214851) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (654191107431) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1308382214851)) * (549755813888000000000000) = (2916617619574247025239) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1308382214851) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2916617619574247025239) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (654191107431)) * (274877906944000000000000) = (1458308809799383994859) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (654191107431) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1458308809799383994859) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F03.g q11EdgeS005G024082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2916617619574247025239) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1458308809799383994859) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0708 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((4124602281879 : Int) * (1099511627776) - (2529381110873) * (1099511627776)) * (549755813888) = (797610585503) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (4124602281879) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2529381110873) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (797610585503) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((4124602282885 : Int) * (1099511627776) - (2529381110867) * (1099511627776)) * (549755813888) = (797610586009) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (4124602282885) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2529381110867) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (797610586009) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F04.g q11EdgeS005G024082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (797610585503) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (797610586009) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (797610585503)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (797610585503) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (797610586009)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (797610586009) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F04.g q11EdgeS005G024082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (1188310185468048159703040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (2376620370936096319406080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((287296568965 : Int) * (1188310185468048159703040000000000000000000000000) - (1530177823245420740919284974474462149930747096481) * (1099511627776)) * (2376620370936096319406080000000000000000000000000) = (-2439357322277239165610970717597012278224531302337) * (1099511627776) * (1188310185468048159703040000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (287296568965) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1530177823245420740919284974474462149930747096481) (1188310185468048159703040000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2439357322277239165610970717597012278224531302337) (2376620370936096319406080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (19012962967488770555248640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (19012962967488770555248640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((35912071123 : Int) * (19012962967488770555248640000000000000000000000000) - (24482845166933595454715584005605517732560858428799) * (137438953472)) * (19012962967488770555248640000000000000000000000000) = (-19514858572896225332300007521631060945451483428799) * (137438953472) * (19012962967488770555248640000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (35912071123) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (24482845166933595454715584005605517732560858428799) (19012962967488770555248640000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-19514858572896225332300007521631060945451483428799) (19012962967488770555248640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082E0.g q11EdgeS005G024082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G024082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F00.g q11EdgeS005G024082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2439357322277239165610970717597012278224531302337) (2376620370936096319406080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-19514858572896225332300007521631060945451483428799) (19012962967488770555248640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (4294967296000000000000) + (-9047221379) * (1)) * (4294967296000000000000) = (-9047221379) * (1) * (4294967296000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-9047221379) (4294967296000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9047221379) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (-217133313047) * (1)) * (103079215104000000000000) = (-217133313047) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-217133313047) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-217133313047) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9047221379) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-217133313047) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-9047221379 : Int) * (1) + (0) * (4294967296000000000000)) * (4294967296000000000000) = (-9047221379) * (4294967296000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-9047221379) (4294967296000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-9047221379) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-217133313047 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-217133313047) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-217133313047) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-217133313047) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9047221379) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-217133313047) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-9047221379 : Int) * (5497558138880000000000) + (-27871148052586630033) * (4294967296000000000000)) * (137438953472000000000000) = (-696778701604176834953) * (4294967296000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-9047221379) (4294967296000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-27871148052586630033) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-696778701604176834953) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-217133313047 : Int) * (16492674416640000000000) + (-83613443882041089907) * (103079215104000000000000)) * (137438953472000000000000) = (-696778699306520166621) * (103079215104000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-217133313047) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-83613443882041089907) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-696778699306520166621) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-696778701604176834953) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-696778699306520166621) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-696778701604176834953 : Int) * (27487790694400000000000) + (-143691886269484317759) * (137438953472000000000000)) * (34359738368000000000000) = (-353809533237899605937) * (137438953472000000000000) * (27487790694400000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-696778701604176834953) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-143691886269484317759) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-353809533237899605937) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-696778699306520166621 : Int) * (137438953472000000000000) + (-718459430933543319737) * (137438953472000000000000)) * (68719476736000000000000) = (-707619065120031743179) * (137438953472000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-696778699306520166621) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-718459430933543319737) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-707619065120031743179) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-353809533237899605937) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-707619065120031743179) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-353809533237899605937 : Int) * (2748779069440000000000) + (-475637813638514219) * (34359738368000000000000)) * (68719476736000000000000) = (-719510011816762067349) * (34359738368000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-353809533237899605937) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-475637813638514219) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-719510011816762067349) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-707619065120031743179 : Int) * (4123168604160000000000) + (-713456702197977899) * (68719476736000000000000)) * (206158430208000000000000) = (-2158530030469994124487) * (68719476736000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-707619065120031743179) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-713456702197977899) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2158530030469994124487) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-719510011816762067349) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2158530030469994124487) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-719510011816762067349 : Int) * (103079215104000000000000) + (839050063354073303057) * (68719476736000000000000)) * (206158430208000000000000) = (-480429908742139595933) * (68719476736000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-719510011816762067349) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (839050063354073303057) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-480429908742139595933) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-2158530030469994124487 : Int) * (34359738368000000000000) + (279683354719406772789) * (206158430208000000000000)) * (206158430208000000000000) = (-480429902153553487753) * (206158430208000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-2158530030469994124487) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (279683354719406772789) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-480429902153553487753) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-480429908742139595933) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-480429902153553487753) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-480429908742139595933 : Int) * (6442450944000000000000) + (124753189592419299311) * (206158430208000000000000)) * (206158430208000000000000) = (3511672158215277982019) * (206158430208000000000000) * (6442450944000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-480429908742139595933) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (124753189592419299311) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3511672158215277982019) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-480429902153553487753 : Int) * (51539607552000000000000) + (998025519270604394461) * (206158430208000000000000)) * (68719476736000000000000) = (1170557391642954696697) * (206158430208000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-480429902153553487753) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (998025519270604394461) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1170557391642954696697) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3511672158215277982019) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1170557391642954696697) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((3511672158215277982019 : Int) * (6871947673600000000000) + (200168980966614864203) * (206158430208000000000000)) * (206158430208000000000000) = (9516741587213723908109) * (206158430208000000000000) * (6871947673600000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (3511672158215277982019) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (200168980966614864203) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9516741587213723908109) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((1170557391642954696697 : Int) * (103079215104000000000000) + (3002534719374222962993) * (68719476736000000000000)) * (206158430208000000000000) = (9516741613677310016077) * (68719476736000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (1170557391642954696697) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3002534719374222962993) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9516741613677310016077) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P07.g q11EdgeS005G024082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9516741587213723908109) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9516741613677310016077) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (9516741587213723908109)) * (103079215104000000000000) = (9516741587213723908109) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9516741587213723908109) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9516741587213723908109) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (9516741613677310016077)) * (103079215104000000000000) = (9516741613677310016077) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9516741613677310016077) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9516741613677310016077) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P07.g q11EdgeS005G024082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9516741587213723908109) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9516741613677310016077) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (2376620370936096319406080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (912622222439460986651934720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-2439357322277239165610970717597012278224531302337 : Int) * (103079215104000000000000) - (9516741613677310016077) * (2376620370936096319406080000000000000000000000000)) * (912622222439460986651934720000000000000000000000000) = (-1020970643023154659061068163306531530569222217363033) * (2376620370936096319406080000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-2439357322277239165610970717597012278224531302337) (2376620370936096319406080000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9516741613677310016077) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1020970643023154659061068163306531530569222217363033) (912622222439460986651934720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (19012962967488770555248640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (912622222439460986651934720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-19514858572896225332300007521631060945451483428799 : Int) * (103079215104000000000000) - (9516741587213723908109) * (19012962967488770555248640000000000000000000000000)) * (912622222439460986651934720000000000000000000000000) = (-1020970642533415607990038375253256917636345276847977) * (19012962967488770555248640000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-19514858572896225332300007521631060945451483428799) (19012962967488770555248640000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9516741587213723908109) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1020970642533415607990038375253256917636345276847977) (912622222439460986651934720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082E0.g q11EdgeS005G024082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G024082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F00.g q11EdgeS005G024082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P07.g q11EdgeS005G024082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1020970643023154659061068163306531530569222217363033) (912622222439460986651934720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1020970642533415607990038375253256917636345276847977) (912622222439460986651934720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (206158430208000000000000) + (57118196679304676479307) * (1)) * (206158430208000000000000) = (57118196679304676479307) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (57118196679304676479307) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (57118196679304676479307) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (13743895347200000000000) + (3807879778698129973709) * (1)) * (13743895347200000000000) = (3807879778698129973709) * (1) * (13743895347200000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (3807879778698129973709) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3807879778698129973709) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57118196679304676479307) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3807879778698129973709) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (65970697666560000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((57118196679304676479307 : Int) * (65970697666560000000000) + (12103240204446505744133) * (206158430208000000000000)) * (549755813888000000000000) = (253175526181866685145927) * (206158430208000000000000) * (65970697666560000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (57118196679304676479307) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (12103240204446505744133) (65970697666560000000000)) = (Li2Lean.P0.Q11Data.N3.frac (253175526181866685145927) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (32985348833280000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((3807879778698129973709 : Int) * (164926744166400000000000) + (30258100511409699764447) * (13743895347200000000000)) * (32985348833280000000000) = (15190531571157451889791) * (13743895347200000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (3807879778698129973709) (13743895347200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (30258100511409699764447) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15190531571157451889791) (32985348833280000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F02.g q11EdgeS005G024082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (253175526181866685145927) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (15190531571157451889791) (32985348833280000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((253175526181866685145927 : Int) * (549755813888000000000000) + (2916617619574247025239) * (549755813888000000000000)) * (274877906944000000000000) = (128046071900720466085583) * (549755813888000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (253175526181866685145927) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2916617619574247025239) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (128046071900720466085583) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (32985348833280000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((15190531571157451889791 : Int) * (274877906944000000000000) + (1458308809799383994859) * (32985348833280000000000)) * (103079215104000000000000) = (48017276963541806153669) * (32985348833280000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (15190531571157451889791) (32985348833280000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1458308809799383994859) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (48017276963541806153669) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F02.g q11EdgeS005G024082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F03.g q11EdgeS005G024082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (128046071900720466085583) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (48017276963541806153669) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((128046071900720466085583 : Int) * (1) + (0) * (274877906944000000000000)) * (274877906944000000000000) = (128046071900720466085583) * (274877906944000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (128046071900720466085583) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (128046071900720466085583) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((48017276963541806153669 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (48017276963541806153669) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (48017276963541806153669) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (48017276963541806153669) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F02.g q11EdgeS005G024082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F03.g q11EdgeS005G024082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F04.g q11EdgeS005G024082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (128046071900720466085583) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (48017276963541806153669) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (912622222439460986651934720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (152103703739910164441989120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-1020970643023154659061068163306531530569222217363033 : Int) * (103079215104000000000000) - (48017276963541806153669) * (912622222439460986651934720000000000000000000000000)) * (152103703739910164441989120000000000000000000000000) = (-241016074214731491821791540629054987849059212333943) * (912622222439460986651934720000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-1020970643023154659061068163306531530569222217363033) (912622222439460986651934720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (48017276963541806153669) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-241016074214731491821791540629054987849059212333943) (152103703739910164441989120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (912622222439460986651934720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (7300977779515687893215477760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-1020970642533415607990038375253256917636345276847977 : Int) * (274877906944000000000000) - (128046071900720466085583) * (912622222439460986651934720000000000000000000000000)) * (7300977779515687893215477760000000000000000000000000) = (-11568771558334545469780526507684426552720240974549441) * (912622222439460986651934720000000000000000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-1020970642533415607990038375253256917636345276847977) (912622222439460986651934720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (128046071900720466085583) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11568771558334545469780526507684426552720240974549441) (7300977779515687893215477760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082E0.g q11EdgeS005G024082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G024082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F00.g q11EdgeS005G024082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P07.g q11EdgeS005G024082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F02.g q11EdgeS005G024082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F03.g q11EdgeS005G024082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F04.g q11EdgeS005G024082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-241016074214731491821791540629054987849059212333943) (152103703739910164441989120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-11568771558334545469780526507684426552720240974549441) (7300977779515687893215477760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (274877906944) - (-76832435989) * (51539607552000000000000)) * (51539607552000000000000) = (18868095318362958314171) * (51539607552000000000000) * (274877906944) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-76832435989) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (18868095318362958314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-307329744043) * (103079215104000000000000)) * (103079215104000000000000) = (37736190644966719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-307329744043) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (37736190644966719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G024082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18868095318362958314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (37736190644966719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (18868095318362958314171)) * (25769803776000000000000) = (18868095318362958314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (18868095318362958314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18868095318362958314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (37736190644966719454039)) * (51539607552000000000000) = (37736190644966719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (37736190644966719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (37736190644966719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G024082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18868095318362958314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (37736190644966719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (152103703739910164441989120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (14259722225616577916436480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-241016074214731491821791540629054987849059212333943 : Int) * (51539607552000000000000) - (37736190644966719454039) * (152103703739910164441989120000000000000000000000000)) * (14259722225616577916436480000000000000000000000000) = (-33035918460674574874799292216435818764770771798397) * (152103703739910164441989120000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-241016074214731491821791540629054987849059212333943) (152103703739910164441989120000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (37736190644966719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-33035918460674574874799292216435818764770771798397) (14259722225616577916436480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (7300977779515687893215477760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (7300977779515687893215477760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-11568771558334545469780526507684426552720240974549441 : Int) * (25769803776000000000000) - (18868095318362958314171) * (7300977779515687893215477760000000000000000000000000)) * (7300977779515687893215477760000000000000000000000000) = (-16914390246725443740940927946635531282940983162049441) * (7300977779515687893215477760000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-11568771558334545469780526507684426552720240974549441) (7300977779515687893215477760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (18868095318362958314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16914390246725443740940927946635531282940983162049441) (7300977779515687893215477760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082E0.g q11EdgeS005G024082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G024082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F00.g q11EdgeS005G024082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P07.g q11EdgeS005G024082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F02.g q11EdgeS005G024082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F03.g q11EdgeS005G024082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F04.g q11EdgeS005G024082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G024082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-33035918460674574874799292216435818764770771798397) (14259722225616577916436480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16914390246725443740940927946635531282940983162049441) (7300977779515687893215477760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G024082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-33035918460674574874799292216435818764770771798397) (14259722225616577916436480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16914390246725443740940927946635531282940983162049441) (7300977779515687893215477760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G024082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082E0.g q11EdgeS005G024082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G024082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F00.g q11EdgeS005G024082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P07.g q11EdgeS005G024082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F02.g q11EdgeS005G024082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F03.g q11EdgeS005G024082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F04.g q11EdgeS005G024082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G024082FS48.v))) q11EdgeS005G024082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082E0.g q11EdgeS005G024082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G024082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F00.g q11EdgeS005G024082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P00.g q11EdgeS005G024082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P01.g q11EdgeS005G024082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P02.g q11EdgeS005G024082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P03.g q11EdgeS005G024082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P04.g q11EdgeS005G024082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P05.g q11EdgeS005G024082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P06.g q11EdgeS005G024082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082P07.g q11EdgeS005G024082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F01.g q11EdgeS005G024082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F02.g q11EdgeS005G024082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F03.g q11EdgeS005G024082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G024082F04.g q11EdgeS005G024082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G024082FS48.v))) = q11EdgeS005G024082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G024082DCore_exact : q11DIcore q11EdgeS005G024082Xp q11EdgeS005G024082Yp q11EdgeS005G024082PE q11EdgeS005G024082FE q11EdgeS005G024082E0 q11EdgeS005G024082E2 q11LiteralS005G024082FS48 = q11EdgeS005G024082D := by
  refine q11DICore082_exact q11EdgeS005G024082Xp q11EdgeS005G024082Yp q11EdgeS005G024082PE q11EdgeS005G024082FE q11EdgeS005G024082E0 q11EdgeS005G024082E2 q11LiteralS005G024082FS48 q11EdgeGlobals082L11 q11EdgeS005G024082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G024082Xp = N3.frac (-6392967209730600000) (7252869784350879881) := by simp only [q11EdgeS005G024082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G024082Yp = N3.frac (-1202907180616351492749) (1450573956870175976200) := by simp only [q11EdgeS005G024082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G024082FS48.c0 = N3.frac (77146089602051961264364731969422616441048142170330335082899942654938519380278918816200253125870786455071916347270628817818406477674205457161396272567662360710590735511264257977299365596715183353012463239770869839071992990706835602637689450453709631752803457945634820797469753783139292634477279655391367732169890466466720262737961151425750948826488421029478277462565058859281430585486485870156831124287382476046456416713763061670506379129423598902619397433629494684662598806899102469876276737551358920587239784600340950761267406009902816205305497483503836560831713271539036899735342837003814076308144148525348254958848867345752350146513535140081698133665285429854406086792029282767716284858193399951704634932820537991070711448634565948798763828375345575770725864087527713399198757335792656905472700171225047806033272210150982577467700045820550865554933071250138570614773460034483634890338627390545537389441) (201592447155147383580759712288326133580637554355317952495586043735116483805916786662464570604156990910923052255854125739135426036831650319562372648809505534735162231320982146517513787418720506933987676737153487296294121172111017979813710702195419803493768834473264214723644230164197926985479141502370181773927385882219576403243467561883330349359559042175059352868185702688868388260876726409817885083196337821858022491705491855008554007406207547332190343313840040551557483824914028754698432955330932549440414379477992243532554064918198467664949582186412617354977499137186574733343817390241738940741858672451534665541534294963557152905176687596913370145606981450139029517162495413307475709079262066120282934558373962296156210072722671297569484930312209425927295026855939736236882166811175652815357687692330862516933776876087756670765023777458148957121373197369865430167247139496046108797026627390545537389441) := by simp only [q11LiteralS005G024082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G024082FS48.c1 = N3.frac (-1336687813368355640202445281144506894838173641766952160300884352464456811569013145925132175784789823247552127282104517535324406885997251564111022077834818884515973717147171191101797059784463019182600978028271852525720572868171422813005396664536683102405114227215546716159435101911826573571995701973914647839518873675221563670595155368172297612432198704748320855391330394144749382561830812170815224495501413476954971605293934869885779991291441383908563431522338579193755053885430225316780096699377448790402207957549678122782714857643176937181618744238918406503071097547918404667052768030264132240362474004745861924032830053140737882131362593459141957047668830317053024450870393509836174289436974826331718761358599934207732412515843671299107865720976598164461996591176572999927521257414495895759004517429457668618330080601722488720259324499425206268423041357048219680504823569624981856504429344069857707484862828235032108736521) (1462123768724919952307846743508812431921875956879307386344308404867343729167297649761522000305452819870499144331680187860802874979210023028295667769060163551953354683582684905921937263945827122828021651880517509050518370527297358777141478808416477969309928951226972571699094792667643238594770251245912665669039266674042558609358230459208232736301092617422440121755116624835227094415464638424241162381045501477274032182652494632834596890980465618179156374426757674257035307654553369841804671658548706754631463489921718850165557558321201687766777613591916585038838484486399618308860858450131330196896545230182658402843352546653515409437255647800927754422659695383161400108105962511653845919979327193593332298917378903074319678824380483013633722142398065893167305617353361427552516472827192128322709766745765221709647396286143886604898300925762736617673405072346386780655916739634403296368694073469528251580544828235032108736521) := by simp only [q11LiteralS005G024082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G024082FS48.s0 = N3.frac (186247135841368204091942591410271410035037899860953188326584730963348978621519158307659134809728886891831696882621521119680079429014812099684532541341242023812048579894455161696672571416622977287494818319462032080293899423551891996988462211479746855953014698193581465446445109311825167401279770506805998479907268449328509069484941852860515488529772253356065472013110963462526738442965842654593285212444990528746663607523971849775111659406288865466240566355932618260249334476617338643869679064931663581445342601878733980729223777556261396302471945438514258337296637670002595765371088186462276023185801681674745875229356330437286112339979498990119143784799294047619280240024811477023292374193349191900439910491170631087629095215420175214695408094571363585010418416186606334616729043807577958339531671525293051108089468513124859429724890287983911303481908905501662250640990279481785040410074317019104000000000) (201592447155147383580759712288326133580637554355317952495586043735116483805916786662464570604156990910923052255854125739135426036831650319562372648809505534735162231320982146517513787418720506933987676737153487296294121172111017979813710702195419803493768834473264214723644230164197926985479141502370181773927385882219576403243467561883330349359559042175059352868185702688868388260876726409817885083196337821858022491705491855008554007406207547332190343313840040551557483824914028754698432955330932549440414379477992243532554064918198467664949582186412617354977499137186574733343817390241738940741858672451534665541534294963557152905176687596913370145606981450139029517162495413307475709079262066120282934558373962296156210072722671297569484930312209425927295026855939736236882166811175652815357687692330862516933776876087756670765023777458148957121373197369865430167247139496046108797026627390545537389441) := by simp only [q11LiteralS005G024082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G024082FS48.s1 = N3.frac (-592512957379741400627492911682734756510207970034846887025717794123074733240030934452607469731531807298278469352395901605909841643309427254298729150775977915367106261363156320299824414827905896956586880349437032205978349238069419815403854663794575348229032056589119540866253034133684545205324532178267457812502402242617320206596437634441212409577668368589394820328958503114809149272260511968088220890076318328695887013140159326358330985417867294207154677387172299487631472676028093589350799839431429244858088205270166077354534723413230241633498430869141579889765933140529282467307204537420346628497916436556422462761537137129435530347415933186661359175242553796389360629080004259084804945479398299684301635458812173891120508676561040327215859103233216261099500428588577240513039573789146959791891692863749722353389535852147507964464613980512596999893790079989401600958031300650763185992908986107604157825154558876762000000000) (1462123768724919952307846743508812431921875956879307386344308404867343729167297649761522000305452819870499144331680187860802874979210023028295667769060163551953354683582684905921937263945827122828021651880517509050518370527297358777141478808416477969309928951226972571699094792667643238594770251245912665669039266674042558609358230459208232736301092617422440121755116624835227094415464638424241162381045501477274032182652494632834596890980465618179156374426757674257035307654553369841804671658548706754631463489921718850165557558321201687766777613591916585038838484486399618308860858450131330196896545230182658402843352546653515409437255647800927754422659695383161400108105962511653845919979327193593332298917378903074319678824380483013633722142398065893167305617353361427552516472827192128322709766745765221709647396286143886604898300925762736617673405072346386780655916739634403296368694073469528251580544828235032108736521) := by simp only [q11LiteralS005G024082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G024082FS48.v.lo = N3.frac (-307329744043) (1099511627776) := by simp only [q11LiteralS005G024082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G024082FS48.v.hi = N3.frac (-76832435989) (274877906944) := by simp only [q11LiteralS005G024082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G024082FS48.d.lo = N3.frac (60170460763) (549755813888) := by simp only [q11LiteralS005G024082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G024082FS48.d.hi = N3.frac (30085230601) (274877906944) := by simp only [q11LiteralS005G024082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G024082P00.g.lo = N3.frac (6181952453) (549755813888) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G024082P00.g.hi = N3.frac (12363904909) (1099511627776) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G024082P00.l.lo = N3.frac (-8057462601) (34359738368) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G024082P00.l.hi = N3.frac (-515677606461) (2199023255552) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G024082P00.a.lo = N3.frac (-66354620115) (1099511627776) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G024082P00.a.hi = N3.frac (-66354620113) (1099511627776) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G024082PE.getD 0 dflt).g.lo = q11EdgeS005G024082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G024082PE.getD 0 dflt).g.lo = N3.frac (6181952453) (549755813888) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G024082PE.getD 0 dflt).g.hi = q11EdgeS005G024082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G024082PE.getD 0 dflt).g.hi = N3.frac (12363904909) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G024082PE.getD 0 dflt).l.lo = q11EdgeS005G024082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G024082PE.getD 0 dflt).l.lo = N3.frac (-8057462601) (34359738368) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G024082PE.getD 0 dflt).l.hi = q11EdgeS005G024082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G024082PE.getD 0 dflt).l.hi = N3.frac (-515677606461) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G024082PE.getD 0 dflt).a.lo = q11EdgeS005G024082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G024082PE.getD 0 dflt).a.lo = N3.frac (-66354620115) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G024082PE.getD 0 dflt).a.hi = q11EdgeS005G024082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G024082PE.getD 0 dflt).a.hi = N3.frac (-66354620113) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-6392967209730600000 : Int) * 1 < (0 : Int) * 7252869784350879881 := by decide +kernel
  have hBridge38 : q11EdgeS005G024082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-6392967209730600000 : Int) * (-515677606461 : Int) * (249206708207468813421754974208 : Int) = (51511094201523962447334478125 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) = N3.frac (51511094201523962447334478125) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3893854815741700209714921472 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-6392967209730600000 : Int) * (-8057462601 : Int) * (3893854815741700209714921472 : Int) = (804860846903494262270165625 : Int) * 7252869784350879881 * 34359738368 := by decide +kernel
  have hBridge48 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) = N3.frac (804860846903494262270165625) (3893854815741700209714921472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1450573956870175976200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-1202907180616351492749 : Int) * 1 < (0 : Int) * 1450573956870175976200 := by decide +kernel
  have hBridge52 : q11EdgeS005G024082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-1202907180616351492749 : Int) * (-66354620113 : Int) * (1594922932527800405899231834931200 : Int) = (79818449000997880497440369060637 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi) = N3.frac (79818449000997880497440369060637) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-1202907180616351492749 : Int) * (-66354620115 : Int) * (318984586505560081179846366986240 : Int) = (15963689800680738971734614409227 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo) = N3.frac (15963689800680738971734614409227) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((51511094201523962447334478125 : Int) * 1594922932527800405899231834931200 + (79818449000997880497440369060637 : Int) * 249206708207468813421754974208) * (1594922932527800405899231834931200 : Int) = (409489451890751240160381029060637 : Int) * 249206708207468813421754974208 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) = N3.frac (409489451890751240160381029060637) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3893854815741700209714921472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((804860846903494262270165625 : Int) * 318984586505560081179846366986240 + (15963689800680738971734614409227 : Int) * 3893854815741700209714921472) * (318984586505560081179846366986240 : Int) = (81897890379014988936906582409227 : Int) * 3893854815741700209714921472 * 318984586505560081179846366986240 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) = N3.frac (81897890379014988936906582409227) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G024082P01.g.lo = N3.frac (21691474815) (549755813888) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G024082P01.g.hi = N3.frac (21691474817) (549755813888) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G024082P01.l.lo = N3.frac (-117073277185) (549755813888) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G024082P01.l.hi = N3.frac (-468293108721) (2199023255552) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G024082P01.a.lo = N3.frac (-236783892965) (1099511627776) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G024082P01.a.hi = N3.frac (-236783892963) (1099511627776) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G024082PE.getD 1 dflt).g.lo = q11EdgeS005G024082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G024082PE.getD 1 dflt).g.lo = N3.frac (21691474815) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G024082PE.getD 1 dflt).g.hi = q11EdgeS005G024082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G024082PE.getD 1 dflt).g.hi = N3.frac (21691474817) (549755813888) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G024082PE.getD 1 dflt).l.lo = q11EdgeS005G024082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G024082PE.getD 1 dflt).l.lo = N3.frac (-117073277185) (549755813888) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G024082PE.getD 1 dflt).l.hi = q11EdgeS005G024082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G024082PE.getD 1 dflt).l.hi = N3.frac (-468293108721) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G024082PE.getD 1 dflt).a.lo = q11EdgeS005G024082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G024082PE.getD 1 dflt).a.lo = N3.frac (-236783892965) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G024082PE.getD 1 dflt).a.hi = q11EdgeS005G024082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G024082PE.getD 1 dflt).a.hi = N3.frac (-236783892963) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-6392967209730600000 : Int) * (-468293108721 : Int) * (249206708207468813421754974208 : Int) = (46777851384314998045633790625 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) = N3.frac (46777851384314998045633790625) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-6392967209730600000 : Int) * (-117073277185 : Int) * (62301677051867203355438743552 : Int) = (11694462846553227546505640625 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge100 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) = N3.frac (11694462846553227546505640625) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1202907180616351492749 : Int) * (-236783892963 : Int) * (1594922932527800405899231834931200 : Int) = (284829045099486280226664486625287 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi) = N3.frac (284829045099486280226664486625287) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1202907180616351492749 : Int) * (-236783892965 : Int) * (318984586505560081179846366986240 : Int) = (56965809020378418917579437922157 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo) = N3.frac (56965809020378418917579437922157) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((46777851384314998045633790625 : Int) * 1594922932527800405899231834931200 + (284829045099486280226664486625287 : Int) * 249206708207468813421754974208) * (1594922932527800405899231834931200 : Int) = (584207293959102267718720746625287 : Int) * 249206708207468813421754974208 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) = N3.frac (584207293959102267718720746625287) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((11694462846553227546505640625 : Int) * 318984586505560081179846366986240 + (56965809020378418917579437922157 : Int) * 62301677051867203355438743552) * (318984586505560081179846366986240 : Int) = (116841458794730943955688317922157 : Int) * 62301677051867203355438743552 * 318984586505560081179846366986240 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) = N3.frac (116841458794730943955688317922157) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G024082P02.g.lo = N3.frac (34954905417) (549755813888) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G024082P02.g.hi = N3.frac (69909810895) (1099511627776) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G024082P02.l.lo = N3.frac (-373515783185) (2199023255552) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G024082P02.l.hi = N3.frac (-373515782791) (2199023255552) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G024082P02.a.lo = N3.frac (-49558206267) (137438953472) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G024082P02.a.hi = N3.frac (-198232825067) (549755813888) := by simp only [q11EdgeS005G024082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G024082PE.getD 2 dflt).g.lo = q11EdgeS005G024082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G024082PE.getD 2 dflt).g.lo = N3.frac (34954905417) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G024082PE.getD 2 dflt).g.hi = q11EdgeS005G024082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G024082PE.getD 2 dflt).g.hi = N3.frac (69909810895) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G024082PE.getD 2 dflt).l.lo = q11EdgeS005G024082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G024082PE.getD 2 dflt).l.lo = N3.frac (-373515783185) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G024082PE.getD 2 dflt).l.hi = q11EdgeS005G024082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G024082PE.getD 2 dflt).l.hi = N3.frac (-373515782791) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G024082PE.getD 2 dflt).a.lo = q11EdgeS005G024082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G024082PE.getD 2 dflt).a.lo = N3.frac (-49558206267) (137438953472) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G024082PE.getD 2 dflt).a.hi = q11EdgeS005G024082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G024082PE.getD 2 dflt).a.hi = N3.frac (-198232825067) (549755813888) := hBridge137.trans hBridge126
  have hInt139 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-6392967209730600000 : Int) * (-373515782791 : Int) * (249206708207468813421754974208 : Int) = (37310533620308127050407884375 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) = N3.frac (37310533620308127050407884375) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-6392967209730600000 : Int) * (-373515783185 : Int) * (249206708207468813421754974208 : Int) = (37310533659664831435311890625 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) = N3.frac (37310533659664831435311890625) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-1202907180616351492749 : Int) * (-198232825067 : Int) * (797461466263900202949615917465600 : Int) = (238455688706959378701896835939183 : Int) * 1450573956870175976200 * 549755813888 := by decide +kernel
  have hBridge153 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi) = N3.frac (238455688706959378701896835939183) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-1202907180616351492749 : Int) * (-49558206267 : Int) * (199365366565975050737403979366400 : Int) = (59613922177040571470628296857983 : Int) * 1450573956870175976200 * 137438953472 := by decide +kernel
  have hBridge158 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo) = N3.frac (59613922177040571470628296857983) (199365366565975050737403979366400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((37310533620308127050407884375 : Int) * 797461466263900202949615917465600 + (238455688706959378701896835939183 : Int) * 249206708207468813421754974208) * (797461466263900202949615917465600 : Int) = (357849396291945385263202065939183 : Int) * 249206708207468813421754974208 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) = N3.frac (357849396291945385263202065939183) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((37310533659664831435311890625 : Int) * 199365366565975050737403979366400 + (59613922177040571470628296857983 : Int) * 249206708207468813421754974208) * (199365366565975050737403979366400 : Int) = (89462349104772436618877809357983 : Int) * 249206708207468813421754974208 * 199365366565975050737403979366400 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) = N3.frac (89462349104772436618877809357983) (199365366565975050737403979366400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G024082P03.g.lo = N3.frac (44659104807) (549755813888) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G024082P03.g.hi = N3.frac (89318209617) (1099511627776) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G024082P03.l.lo = N3.frac (-242565767075) (2199023255552) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G024082P03.l.hi = N3.frac (-242565767071) (2199023255552) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G024082P03.a.lo = N3.frac (-135118701851) (274877906944) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G024082P03.a.hi = N3.frac (-270237403701) (549755813888) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G024082PE.getD 3 dflt).g.lo = q11EdgeS005G024082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G024082PE.getD 3 dflt).g.lo = N3.frac (44659104807) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G024082PE.getD 3 dflt).g.hi = q11EdgeS005G024082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G024082PE.getD 3 dflt).g.hi = N3.frac (89318209617) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G024082PE.getD 3 dflt).l.lo = q11EdgeS005G024082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G024082PE.getD 3 dflt).l.lo = N3.frac (-242565767075) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G024082PE.getD 3 dflt).l.hi = q11EdgeS005G024082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G024082PE.getD 3 dflt).l.hi = N3.frac (-242565767071) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G024082PE.getD 3 dflt).a.lo = q11EdgeS005G024082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G024082PE.getD 3 dflt).a.lo = N3.frac (-135118701851) (274877906944) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G024082PE.getD 3 dflt).a.hi = q11EdgeS005G024082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G024082PE.getD 3 dflt).a.hi = N3.frac (-270237403701) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-6392967209730600000 : Int) * (-242565767071 : Int) * (249206708207468813421754974208 : Int) = (24229921798250836316579259375 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) = N3.frac (24229921798250836316579259375) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-6392967209730600000 : Int) * (-242565767075 : Int) * (249206708207468813421754974208 : Int) = (24229921798650396767187421875 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) = N3.frac (24229921798650396767187421875) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-1202907180616351492749 : Int) * (-270237403701 : Int) * (797461466263900202949615917465600 : Int) = (325070513383052700347725487264049 : Int) * 1450573956870175976200 * 549755813888 := by decide +kernel
  have hBridge201 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi) = N3.frac (325070513383052700347725487264049) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-1202907180616351492749 : Int) * (-135118701851 : Int) * (398730733131950101474807958732800 : Int) = (162535256692127803764170919378399 : Int) * 1450573956870175976200 * 274877906944 := by decide +kernel
  have hBridge206 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo) = N3.frac (162535256692127803764170919378399) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((24229921798250836316579259375 : Int) * 797461466263900202949615917465600 + (325070513383052700347725487264049 : Int) * 249206708207468813421754974208) * (797461466263900202949615917465600 : Int) = (402606263137455376560779117264049 : Int) * 249206708207468813421754974208 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) = N3.frac (402606263137455376560779117264049) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((24229921798650396767187421875 : Int) * 398730733131950101474807958732800 + (162535256692127803764170919378399 : Int) * 249206708207468813421754974208) * (398730733131950101474807958732800 : Int) = (201303131569968438591670794378399 : Int) * 249206708207468813421754974208 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) = N3.frac (201303131569968438591670794378399) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G024082P04.g.lo = N3.frac (24933431919) (274877906944) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G024082P04.g.hi = N3.frac (99733727679) (1099511627776) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G024082P04.l.lo = N3.frac (-43853928313) (1099511627776) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G024082P04.l.hi = N3.frac (-5481741039) (137438953472) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G024082P04.a.lo = N3.frac (-333424574705) (549755813888) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G024082P04.a.hi = N3.frac (-20839035919) (34359738368) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G024082PE.getD 4 dflt).g.lo = q11EdgeS005G024082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G024082PE.getD 4 dflt).g.lo = N3.frac (24933431919) (274877906944) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G024082PE.getD 4 dflt).g.hi = q11EdgeS005G024082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G024082PE.getD 4 dflt).g.hi = N3.frac (99733727679) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G024082PE.getD 4 dflt).l.lo = q11EdgeS005G024082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G024082PE.getD 4 dflt).l.lo = N3.frac (-43853928313) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G024082PE.getD 4 dflt).l.hi = q11EdgeS005G024082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G024082PE.getD 4 dflt).l.hi = N3.frac (-5481741039) (137438953472) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G024082PE.getD 4 dflt).a.lo = q11EdgeS005G024082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G024082PE.getD 4 dflt).a.lo = N3.frac (-333424574705) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G024082PE.getD 4 dflt).a.hi = q11EdgeS005G024082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G024082PE.getD 4 dflt).a.hi = N3.frac (-20839035919) (34359738368) := hBridge233.trans hBridge222
  have hInt235 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-6392967209730600000 : Int) * (-5481741039 : Int) * (15575419262966800838859685888 : Int) = (547571729915024221157709375 : Int) * 7252869784350879881 * 137438953472 := by decide +kernel
  have hBridge239 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) = N3.frac (547571729915024221157709375) (15575419262966800838859685888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-6392967209730600000 : Int) * (-43853928313 : Int) * (124603354103734406710877487104 : Int) = (4380573839420083881913715625 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) = N3.frac (4380573839420083881913715625) (124603354103734406710877487104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (49841341641493762684350994841600 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-1202907180616351492749 : Int) * (-20839035919 : Int) * (49841341641493762684350994841600 : Int) = (25067425944087169316125679051331 : Int) * 1450573956870175976200 * 34359738368 := by decide +kernel
  have hBridge249 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi) = N3.frac (25067425944087169316125679051331) (49841341641493762684350994841600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-1202907180616351492749 : Int) * (-333424574705 : Int) * (159492293252780040589923183493120 : Int) = (80215763021319523247725443262809 : Int) * 1450573956870175976200 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo) = N3.frac (80215763021319523247725443262809) (159492293252780040589923183493120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (49841341641493762684350994841600 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (49841341641493762684350994841600 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((547571729915024221157709375 : Int) * 49841341641493762684350994841600 + (25067425944087169316125679051331 : Int) * 15575419262966800838859685888) * (49841341641493762684350994841600 : Int) = (26819655479815246823830349051331 : Int) * 15575419262966800838859685888 * 49841341641493762684350994841600 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) = N3.frac (26819655479815246823830349051331) (49841341641493762684350994841600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((4380573839420083881913715625 : Int) * 159492293252780040589923183493120 + (80215763021319523247725443262809 : Int) * 124603354103734406710877487104) * (159492293252780040589923183493120 : Int) = (85822897535777230616574999262809 : Int) * 124603354103734406710877487104 * 159492293252780040589923183493120 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) = N3.frac (85822897535777230616574999262809) (159492293252780040589923183493120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G024082P05.g.lo = N3.frac (100007235533) (1099511627776) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G024082P05.g.hi = N3.frac (100007235537) (1099511627776) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G024082P05.l.lo = N3.frac (40208606505) (1099511627776) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G024082P05.l.hi = N3.frac (20104303253) (549755813888) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G024082P05.a.lo = N3.frac (-193974885959) (274877906944) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G024082P05.a.hi = N3.frac (-387949771917) (549755813888) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G024082PE.getD 5 dflt).g.lo = q11EdgeS005G024082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G024082PE.getD 5 dflt).g.lo = N3.frac (100007235533) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G024082PE.getD 5 dflt).g.hi = q11EdgeS005G024082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G024082PE.getD 5 dflt).g.hi = N3.frac (100007235537) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G024082PE.getD 5 dflt).l.lo = q11EdgeS005G024082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G024082PE.getD 5 dflt).l.lo = N3.frac (40208606505) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G024082PE.getD 5 dflt).l.hi = q11EdgeS005G024082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G024082PE.getD 5 dflt).l.hi = N3.frac (20104303253) (549755813888) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G024082PE.getD 5 dflt).a.lo = q11EdgeS005G024082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G024082PE.getD 5 dflt).a.lo = N3.frac (-193974885959) (274877906944) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G024082PE.getD 5 dflt).a.hi = q11EdgeS005G024082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G024082PE.getD 5 dflt).a.hi = N3.frac (-387949771917) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-6392967209730600000 : Int) * (20104303253 : Int) * (62301677051867203355438743552 : Int) = (-2008221116732956794275653125 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge287 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) = N3.frac (-2008221116732956794275653125) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-6392967209730600000 : Int) * (40208606505 : Int) * (124603354103734406710877487104 : Int) = (-4016442233366023475899265625 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) = N3.frac (-4016442233366023475899265625) (124603354103734406710877487104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-1202907180616351492749 : Int) * (-387949771917 : Int) * (797461466263900202949615917465600 : Int) = (466667566357435085092677029329833 : Int) * 1450573956870175976200 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi) = N3.frac (466667566357435085092677029329833) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-1202907180616351492749 : Int) * (-193974885959 : Int) * (398730733131950101474807958732800 : Int) = (233333783179318996136646690411291 : Int) * 1450573956870175976200 * 274877906944 := by decide +kernel
  have hBridge302 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo) = N3.frac (233333783179318996136646690411291) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-2008221116732956794275653125 : Int) * 797461466263900202949615917465600 + (466667566357435085092677029329833 : Int) * 62301677051867203355438743552) * (797461466263900202949615917465600 : Int) = (440962336063253238125948669329833 : Int) * 62301677051867203355438743552 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) = N3.frac (440962336063253238125948669329833) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-4016442233366023475899265625 : Int) * 398730733131950101474807958732800 + (233333783179318996136646690411291 : Int) * 124603354103734406710877487104) * (398730733131950101474807958732800 : Int) = (220481168032547721013769040411291 : Int) * 124603354103734406710877487104 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) = N3.frac (220481168032547721013769040411291) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G024082P06.g.lo = N3.frac (22393299345) (274877906944) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G024082P06.g.hi = N3.frac (44786598693) (549755813888) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G024082P06.l.lo = N3.frac (253831940979) (2199023255552) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G024082P06.l.hi = N3.frac (253831940983) (2199023255552) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G024082P06.a.lo = N3.frac (-108652702861) (137438953472) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G024082P06.a.hi = N3.frac (-217305405721) (274877906944) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G024082PE.getD 6 dflt).g.lo = q11EdgeS005G024082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G024082PE.getD 6 dflt).g.lo = N3.frac (22393299345) (274877906944) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G024082PE.getD 6 dflt).g.hi = q11EdgeS005G024082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G024082PE.getD 6 dflt).g.hi = N3.frac (44786598693) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G024082PE.getD 6 dflt).l.lo = q11EdgeS005G024082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G024082PE.getD 6 dflt).l.lo = N3.frac (253831940979) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G024082PE.getD 6 dflt).l.hi = q11EdgeS005G024082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G024082PE.getD 6 dflt).l.hi = N3.frac (253831940983) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G024082PE.getD 6 dflt).a.lo = q11EdgeS005G024082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G024082PE.getD 6 dflt).a.lo = N3.frac (-108652702861) (137438953472) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G024082PE.getD 6 dflt).a.hi = q11EdgeS005G024082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G024082PE.getD 6 dflt).a.hi = N3.frac (-217305405721) (274877906944) := hBridge329.trans hBridge318
  have hInt331 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-6392967209730600000 : Int) * (253831940983 : Int) * (249206708207468813421754974208 : Int) = (-25355301179477997539518434375 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) = N3.frac (-25355301179477997539518434375) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-6392967209730600000 : Int) * (253831940979 : Int) * (249206708207468813421754974208 : Int) = (-25355301179078437088910271875 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) = N3.frac (-25355301179078437088910271875) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-1202907180616351492749 : Int) * (-217305405721 : Int) * (398730733131950101474807958732800 : Int) = (261398232928540487978565434617029 : Int) * 1450573956870175976200 * 274877906944 := by decide +kernel
  have hBridge345 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi) = N3.frac (261398232928540487978565434617029) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-1202907180616351492749 : Int) * (-108652702861 : Int) * (199365366565975050737403979366400 : Int) = (130699116464871697579590893054889 : Int) * 1450573956870175976200 * 137438953472 := by decide +kernel
  have hBridge350 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo) = N3.frac (130699116464871697579590893054889) (199365366565975050737403979366400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-25355301179477997539518434375 : Int) * 398730733131950101474807958732800 + (261398232928540487978565434617029 : Int) * 249206708207468813421754974208) * (398730733131950101474807958732800 : Int) = (220829751041375691915335939617029 : Int) * 249206708207468813421754974208 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) = N3.frac (220829751041375691915335939617029) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-25355301179078437088910271875 : Int) * 199365366565975050737403979366400 + (130699116464871697579590893054889 : Int) * 249206708207468813421754974208) * (199365366565975050737403979366400 : Int) = (110414875521608947908462675554889 : Int) * 249206708207468813421754974208 * 199365366565975050737403979366400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) = N3.frac (110414875521608947908462675554889) (199365366565975050737403979366400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G024082P07.g.lo = N3.frac (17070496577) (274877906944) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G024082P07.g.hi = N3.frac (17070496589) (274877906944) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G024082P07.l.lo = N3.frac (213567326787) (1099511627776) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G024082P07.l.hi = N3.frac (427134653673) (2199023255552) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G024082P07.a.lo = N3.frac (-59306569777) (68719476736) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G024082P07.a.hi = N3.frac (-474452558215) (549755813888) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G024082PE.getD 7 dflt).g.lo = q11EdgeS005G024082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G024082PE.getD 7 dflt).g.lo = N3.frac (17070496577) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G024082PE.getD 7 dflt).g.hi = q11EdgeS005G024082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G024082PE.getD 7 dflt).g.hi = N3.frac (17070496589) (274877906944) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G024082PE.getD 7 dflt).l.lo = q11EdgeS005G024082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G024082PE.getD 7 dflt).l.lo = N3.frac (213567326787) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G024082PE.getD 7 dflt).l.hi = q11EdgeS005G024082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G024082PE.getD 7 dflt).l.hi = N3.frac (427134653673) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G024082PE.getD 7 dflt).a.lo = q11EdgeS005G024082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G024082PE.getD 7 dflt).a.lo = N3.frac (-59306569777) (68719476736) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G024082PE.getD 7 dflt).a.hi = q11EdgeS005G024082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G024082PE.getD 7 dflt).a.hi = N3.frac (-474452558215) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-6392967209730600000 : Int) * (427134653673 : Int) * (249206708207468813421754974208 : Int) = (-42666528672986327916101465625 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) = N3.frac (-42666528672986327916101465625) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-6392967209730600000 : Int) * (213567326787 : Int) * (124603354103734406710877487104 : Int) = (-21333264331548603381774721875 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) = N3.frac (-21333264331548603381774721875) (124603354103734406710877487104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-1202907180616351492749 : Int) * (-474452558215 : Int) * (159492293252780040589923183493120 : Int) = (114144477827724205238879414576607 : Int) * 1450573956870175976200 * 549755813888 := by decide +kernel
  have hBridge393 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi) = N3.frac (114144477827724205238879414576607) (159492293252780040589923183493120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-1202907180616351492749 : Int) * (-59306569777 : Int) * (99682683282987525368701989683200 : Int) = (71340298642477991671876678046973 : Int) * 1450573956870175976200 * 68719476736 := by decide +kernel
  have hBridge398 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo) = N3.frac (71340298642477991671876678046973) (99682683282987525368701989683200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-42666528672986327916101465625 : Int) * 159492293252780040589923183493120 + (114144477827724205238879414576607 : Int) * 249206708207468813421754974208) * (159492293252780040589923183493120 : Int) = (86837899477012955372574476576607 : Int) * 249206708207468813421754974208 * 159492293252780040589923183493120 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)) = N3.frac (86837899477012955372574476576607) (159492293252780040589923183493120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-21333264331548603381774721875 : Int) * 99682683282987525368701989683200 + (71340298642477991671876678046973 : Int) * 124603354103734406710877487104) * (99682683282987525368701989683200 : Int) = (54273687177239108966456900546973 : Int) * 124603354103734406710877487104 * 99682683282987525368701989683200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)) = N3.frac (54273687177239108966456900546973) (99682683282987525368701989683200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G024082P08.g.lo = N3.frac (36254949349) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G024082P08.g.hi = N3.frac (36254949353) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G024082P08.l.lo = N3.frac (149238145071) (549755813888) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G024082P08.l.hi = N3.frac (298476290143) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G024082P08.a.lo = N3.frac (-1017060777889) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G024082P08.a.hi = N3.frac (-1017060777887) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G024082PE.getD 8 dflt).g.lo = q11EdgeS005G024082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G024082PE.getD 8 dflt).g.lo = N3.frac (36254949349) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G024082PE.getD 8 dflt).g.hi = q11EdgeS005G024082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G024082PE.getD 8 dflt).g.hi = N3.frac (36254949353) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G024082PE.getD 8 dflt).l.lo = q11EdgeS005G024082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G024082PE.getD 8 dflt).l.lo = N3.frac (149238145071) (549755813888) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G024082PE.getD 8 dflt).l.hi = q11EdgeS005G024082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G024082PE.getD 8 dflt).l.hi = N3.frac (298476290143) (1099511627776) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G024082PE.getD 8 dflt).a.lo = q11EdgeS005G024082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G024082PE.getD 8 dflt).a.lo = N3.frac (-1017060777889) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G024082PE.getD 8 dflt).a.hi = q11EdgeS005G024082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G024082PE.getD 8 dflt).a.hi = N3.frac (-1017060777887) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-6392967209730600000 : Int) * (298476290143 : Int) * (124603354103734406710877487104 : Int) = (-29814830246347432788523059375 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge431 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) = N3.frac (-29814830246347432788523059375) (124603354103734406710877487104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-6392967209730600000 : Int) * (149238145071 : Int) * (62301677051867203355438743552 : Int) = (-14907415123123771337935509375 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge436 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) = N3.frac (-14907415123123771337935509375) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-1202907180616351492749 : Int) * (-1017060777887 : Int) * (1594922932527800405899231834931200 : Int) = (1223429712843524457327111580041363 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi) = N3.frac (1223429712843524457327111580041363) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-1202907180616351492749 : Int) * (-1017060777889 : Int) * (1594922932527800405899231834931200 : Int) = (1223429712845930271688344283026861 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo) = N3.frac (1223429712845930271688344283026861) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-29814830246347432788523059375 : Int) * 1594922932527800405899231834931200 + (1223429712843524457327111580041363 : Int) * 124603354103734406710877487104) * (1594922932527800405899231834931200 : Int) = (841799885690277317634016420041363 : Int) * 124603354103734406710877487104 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi)) = N3.frac (841799885690277317634016420041363) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-14907415123123771337935509375 : Int) * 1594922932527800405899231834931200 + (1223429712845930271688344283026861 : Int) * 62301677051867203355438743552) * (1594922932527800405899231834931200 : Int) = (841799885693961725437195243026861 : Int) * 62301677051867203355438743552 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo)) = N3.frac (841799885693961725437195243026861) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G024082F00.g.lo = N3.frac (-98515852439) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G024082F00.g.hi = N3.frac (-98515852435) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G024082F00.l.lo = N3.frac (15153759025) (274877906944) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G024082F00.l.hi = N3.frac (60615036101) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G024082F00.a.lo = N3.frac (799337376003) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G024082F00.a.hi = N3.frac (799337376005) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G024082FE.getD 0 dflt).g.lo = q11EdgeS005G024082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G024082FE.getD 0 dflt).g.lo = N3.frac (-98515852439) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G024082FE.getD 0 dflt).g.hi = q11EdgeS005G024082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G024082FE.getD 0 dflt).g.hi = N3.frac (-98515852435) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G024082FE.getD 0 dflt).l.lo = q11EdgeS005G024082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G024082FE.getD 0 dflt).l.lo = N3.frac (15153759025) (274877906944) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G024082FE.getD 0 dflt).l.hi = q11EdgeS005G024082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G024082FE.getD 0 dflt).l.hi = N3.frac (60615036101) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G024082FE.getD 0 dflt).a.lo = q11EdgeS005G024082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G024082FE.getD 0 dflt).a.lo = N3.frac (799337376003) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G024082FE.getD 0 dflt).a.hi = q11EdgeS005G024082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G024082FE.getD 0 dflt).a.hi = N3.frac (799337376005) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-6392967209730600000 : Int) * (60615036101 : Int) * (124603354103734406710877487104 : Int) = (-6054842784536399335693603125 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) = N3.frac (-6054842784536399335693603125) (124603354103734406710877487104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-6392967209730600000 : Int) * (15153759025 : Int) * (31150838525933601677719371776 : Int) = (-1513710696109127305760390625 : Int) * 7252869784350879881 * 274877906944 := by decide +kernel
  have hBridge484 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) = N3.frac (-1513710696109127305760390625) (31150838525933601677719371776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-1202907180616351492749 : Int) * (799337376005 : Int) * (318984586505560081179846366986240 : Int) = (-192305733866289400162150088817549 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi) = N3.frac (-192305733866289400162150088817549) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-1202907180616351492749 : Int) * (799337376003 : Int) * (1594922932527800405899231834931200 : Int) = (-961528669329041186449517741102247 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo) = N3.frac (-961528669329041186449517741102247) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-6054842784536399335693603125 : Int) * 318984586505560081179846366986240 + (-192305733866289400162150088817549 : Int) * 124603354103734406710877487104) * (318984586505560081179846366986240 : Int) = (-207806131394702582461525712817549 : Int) * 124603354103734406710877487104 * 318984586505560081179846366986240 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)) = N3.frac (-207806131394702582461525712817549) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-1513710696109127305760390625 : Int) * 1594922932527800405899231834931200 + (-961528669329041186449517741102247 : Int) * 31150838525933601677719371776) * (1594922932527800405899231834931200 : Int) = (-1039030656969828504504449741102247 : Int) * 31150838525933601677719371776 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)) = N3.frac (-1039030656969828504504449741102247) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G024082F01.g.lo = N3.frac (146474145021) (549755813888) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G024082F01.g.hi = N3.frac (146474145023) (549755813888) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G024082F01.l.lo = N3.frac (692026782001) (1099511627776) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G024082F01.l.hi = N3.frac (346013391001) (549755813888) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G024082F01.a.lo = N3.frac (78101471749) (68719476736) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G024082F01.a.hi = N3.frac (624811773993) (549755813888) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G024082FE.getD 1 dflt).g.lo = q11EdgeS005G024082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G024082FE.getD 1 dflt).g.lo = N3.frac (146474145021) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G024082FE.getD 1 dflt).g.hi = q11EdgeS005G024082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G024082FE.getD 1 dflt).g.hi = N3.frac (146474145023) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G024082FE.getD 1 dflt).l.lo = q11EdgeS005G024082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G024082FE.getD 1 dflt).l.lo = N3.frac (692026782001) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G024082FE.getD 1 dflt).l.hi = q11EdgeS005G024082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G024082FE.getD 1 dflt).l.hi = N3.frac (346013391001) (549755813888) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G024082FE.getD 1 dflt).a.lo = q11EdgeS005G024082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G024082FE.getD 1 dflt).a.lo = N3.frac (78101471749) (68719476736) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G024082FE.getD 1 dflt).a.hi = q11EdgeS005G024082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G024082FE.getD 1 dflt).a.hi = N3.frac (624811773993) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-6392967209730600000 : Int) * (346013391001 : Int) * (62301677051867203355438743552 : Int) = (-34563316606204469838661415625 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge527 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) = N3.frac (-34563316606204469838661415625) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-6392967209730600000 : Int) * (692026782001 : Int) * (124603354103734406710877487104 : Int) = (-69126633212309049564670790625 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge532 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) = N3.frac (-69126633212309049564670790625) (124603354103734406710877487104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-1202907180616351492749 : Int) * (624811773993 : Int) * (797461466263900202949615917465600 : Int) = (-751590569469820639327736366276757 : Int) * 1450573956870175976200 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi) = N3.frac (-751590569469820639327736366276757) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-1202907180616351492749 : Int) * (78101471749 : Int) * (99682683282987525368701989683200 : Int) = (-93948821183577216518390001848001 : Int) * 1450573956870175976200 * 68719476736 := by decide +kernel
  have hBridge542 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo) = N3.frac (-93948821183577216518390001848001) (99682683282987525368701989683200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-34563316606204469838661415625 : Int) * 797461466263900202949615917465600 + (-751590569469820639327736366276757 : Int) * 62301677051867203355438743552) * (797461466263900202949615917465600 : Int) = (-1194001022029237853262602486276757 : Int) * 62301677051867203355438743552 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) = N3.frac (-1194001022029237853262602486276757) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-69126633212309049564670790625 : Int) * 99682683282987525368701989683200 + (-93948821183577216518390001848001 : Int) * 124603354103734406710877487104) * (99682683282987525368701989683200 : Int) = (-149250127753424456170126634348001 : Int) * 124603354103734406710877487104 * 99682683282987525368701989683200 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) = N3.frac (-149250127753424456170126634348001) (99682683282987525368701989683200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G024082F02.g.lo = N3.frac (1220998896011) (1099511627776) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G024082F02.g.hi = N3.frac (76312431001) (68719476736) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G024082F02.l.lo = N3.frac (2276117111309) (2199023255552) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G024082F02.l.hi = N3.frac (2276117111311) (2199023255552) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G024082F02.a.lo = N3.frac (1414566036267) (1099511627776) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G024082F02.a.hi = N3.frac (1414566036269) (1099511627776) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G024082FE.getD 2 dflt).g.lo = q11EdgeS005G024082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G024082FE.getD 2 dflt).g.lo = N3.frac (1220998896011) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G024082FE.getD 2 dflt).g.hi = q11EdgeS005G024082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G024082FE.getD 2 dflt).g.hi = N3.frac (76312431001) (68719476736) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G024082FE.getD 2 dflt).l.lo = q11EdgeS005G024082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G024082FE.getD 2 dflt).l.lo = N3.frac (2276117111309) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G024082FE.getD 2 dflt).l.hi = q11EdgeS005G024082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G024082FE.getD 2 dflt).l.hi = N3.frac (2276117111311) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G024082FE.getD 2 dflt).a.lo = q11EdgeS005G024082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G024082FE.getD 2 dflt).a.lo = N3.frac (1414566036267) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G024082FE.getD 2 dflt).a.hi = q11EdgeS005G024082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G024082FE.getD 2 dflt).a.hi = N3.frac (1414566036269) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-6392967209730600000 : Int) * (2276117111311 : Int) * (249206708207468813421754974208 : Int) = (-227361594658093080664419009375 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) = N3.frac (-227361594658093080664419009375) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-6392967209730600000 : Int) * (2276117111309 : Int) * (249206708207468813421754974208 : Int) = (-227361594657893300439114928125 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) = N3.frac (-227361594657893300439114928125) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-1202907180616351492749 : Int) * (1414566036269 : Int) * (1594922932527800405899231834931200 : Int) = (-1701591642483990399466434224513481 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi) = N3.frac (-1701591642483990399466434224513481) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-1202907180616351492749 : Int) * (1414566036267 : Int) * (1594922932527800405899231834931200 : Int) = (-1701591642481584585105201521527983 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo) = N3.frac (-1701591642481584585105201521527983) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-227361594658093080664419009375 : Int) * 1594922932527800405899231834931200 + (-1701591642483990399466434224513481 : Int) * 249206708207468813421754974208) * (1594922932527800405899231834931200 : Int) = (-3156705848295786115718715884513481 : Int) * 249206708207468813421754974208 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)) = N3.frac (-3156705848295786115718715884513481) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-227361594657893300439114928125 : Int) * 1594922932527800405899231834931200 + (-1701591642481584585105201521527983 : Int) * 249206708207468813421754974208) * (1594922932527800405899231834931200 : Int) = (-3156705848292101707915537061527983 : Int) * 249206708207468813421754974208 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)) = N3.frac (-3156705848292101707915537061527983) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G024082F03.g.lo = N3.frac (2529381110867) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G024082F03.g.hi = N3.frac (2529381110873) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G024082F03.l.lo = N3.frac (731829080561) (549755813888) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G024082F03.l.hi = N3.frac (1463658161123) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G024082F03.a.lo = N3.frac (1496095561519) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G024082F03.a.hi = N3.frac (1496095561521) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G024082FE.getD 3 dflt).g.lo = q11EdgeS005G024082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G024082FE.getD 3 dflt).g.lo = N3.frac (2529381110867) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G024082FE.getD 3 dflt).g.hi = q11EdgeS005G024082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G024082FE.getD 3 dflt).g.hi = N3.frac (2529381110873) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G024082FE.getD 3 dflt).l.lo = q11EdgeS005G024082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G024082FE.getD 3 dflt).l.lo = N3.frac (731829080561) (549755813888) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G024082FE.getD 3 dflt).l.hi = q11EdgeS005G024082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G024082FE.getD 3 dflt).l.hi = N3.frac (1463658161123) (1099511627776) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G024082FE.getD 3 dflt).a.lo = q11EdgeS005G024082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G024082FE.getD 3 dflt).a.lo = N3.frac (1496095561519) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G024082FE.getD 3 dflt).a.hi = q11EdgeS005G024082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G024082FE.getD 3 dflt).a.hi = N3.frac (1496095561521) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-6392967209730600000 : Int) * (1463658161123 : Int) * (124603354103734406710877487104 : Int) = (-146204978598655097940991621875 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge623 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) = N3.frac (-146204978598655097940991621875) (124603354103734406710877487104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-6392967209730600000 : Int) * (731829080561 : Int) * (62301677051867203355438743552 : Int) = (-73102489299277603914169790625 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge628 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) = N3.frac (-73102489299277603914169790625) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-1202907180616351492749 : Int) * (1496095561521 : Int) * (1594922932527800405899231834931200 : Int) = (-1799664093841863353418621714911229 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi) = N3.frac (-1799664093841863353418621714911229) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-1202907180616351492749 : Int) * (1496095561519 : Int) * (1594922932527800405899231834931200 : Int) = (-1799664093839457539057389011925731 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo) = N3.frac (-1799664093839457539057389011925731) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-146204978598655097940991621875 : Int) * 1594922932527800405899231834931200 + (-1799664093841863353418621714911229 : Int) * 124603354103734406710877487104) * (1594922932527800405899231834931200 : Int) = (-3671087819904648607063314474911229 : Int) * 124603354103734406710877487104 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)) = N3.frac (-3671087819904648607063314474911229) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-73102489299277603914169790625 : Int) * 1594922932527800405899231834931200 + (-1799664093839457539057389011925731 : Int) * 62301677051867203355438743552) * (1594922932527800405899231834931200 : Int) = (-3671087819900964199260135651925731 : Int) * 62301677051867203355438743552 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)) = N3.frac (-3671087819900964199260135651925731) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G024082F04.g.lo = N3.frac (4124602281879) (1099511627776) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G024082F04.g.hi = N3.frac (4124602282885) (1099511627776) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G024082F04.l.lo = N3.frac (1717383465741) (1099511627776) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G024082F04.l.hi = N3.frac (3434766931909) (2199023255552) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G024082F04.a.lo = N3.frac (772102414791) (549755813888) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G024082F04.a.hi = N3.frac (96512801849) (68719476736) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G024082FE.getD 4 dflt).g.lo = q11EdgeS005G024082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G024082FE.getD 4 dflt).g.lo = N3.frac (4124602281879) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G024082FE.getD 4 dflt).g.hi = q11EdgeS005G024082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G024082FE.getD 4 dflt).g.hi = N3.frac (4124602282885) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G024082FE.getD 4 dflt).l.lo = q11EdgeS005G024082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G024082FE.getD 4 dflt).l.lo = N3.frac (1717383465741) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G024082FE.getD 4 dflt).l.hi = q11EdgeS005G024082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G024082FE.getD 4 dflt).l.hi = N3.frac (3434766931909) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G024082FE.getD 4 dflt).a.lo = q11EdgeS005G024082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G024082FE.getD 4 dflt).a.lo = N3.frac (772102414791) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G024082FE.getD 4 dflt).a.hi = q11EdgeS005G024082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G024082FE.getD 4 dflt).a.hi = N3.frac (96512801849) (68719476736) := hBridge665.trans hBridge654
  have hInt667 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-6392967209730600000 : Int) * (3434766931909 : Int) * (249206708207468813421754974208 : Int) = (-343099255761893960819276803125 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.hi) = N3.frac (-343099255761893960819276803125) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-6392967209730600000 : Int) * (1717383465741 : Int) * (124603354103734406710877487104 : Int) = (-171549627859620441358427728125 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.lo) = N3.frac (-171549627859620441358427728125) (124603354103734406710877487104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-1202907180616351492749 : Int) * (96512801849 : Int) * (99682683282987525368701989683200 : Int) = (-116095942365565185309019597292901 : Int) * 1450573956870175976200 * 68719476736 := by decide +kernel
  have hBridge681 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.hi) = N3.frac (-116095942365565185309019597292901) (99682683282987525368701989683200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-1202907180616351492749 : Int) * (772102414791 : Int) * (797461466263900202949615917465600 : Int) = (-928767538923318575291540426850459 : Int) * 1450573956870175976200 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.lo) = N3.frac (-928767538923318575291540426850459) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-343099255761893960819276803125 : Int) * 99682683282987525368701989683200 + (-116095942365565185309019597292901 : Int) * 249206708207468813421754974208) * (99682683282987525368701989683200 : Int) = (-253335644670322769636730318542901 : Int) * 249206708207468813421754974208 * 99682683282987525368701989683200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.hi)) = N3.frac (-253335644670322769636730318542901) (99682683282987525368701989683200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-171549627859620441358427728125 : Int) * 797461466263900202949615917465600 + (-928767538923318575291540426850459 : Int) * 124603354103734406710877487104) * (797461466263900202949615917465600 : Int) = (-2026685157224889399985477886850459 : Int) * 124603354103734406710877487104 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.lo)) = N3.frac (-2026685157224889399985477886850459) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G024082E0.g.lo = N3.frac (-25088764943) (549755813888) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G024082E0.g.hi = N3.frac (-50177529879) (1099511627776) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G024082E0.l.lo = N3.frac (-449771357925) (2199023255552) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G024082E0.l.hi = N3.frac (-112442839471) (549755813888) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G024082E0.a.lo = N3.frac (275788175169) (1099511627776) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G024082E0.a.hi = N3.frac (275788175171) (1099511627776) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-6392967209730600000 : Int) * (-112442839471 : Int) * (62301677051867203355438743552 : Int) = (11231927901673510077445509375 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge707 : (q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) = N3.frac (11231927901673510077445509375) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-6392967209730600000 : Int) * (-449771357925 : Int) * (249206708207468813421754974208 : Int) = (44927711610789534928515703125 : Int) * 7252869784350879881 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) = N3.frac (44927711610789534928515703125) (249206708207468813421754974208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-1202907180616351492749 : Int) * (275788175171 : Int) * (1594922932527800405899231834931200 : Int) = (-331747576242276081229168548335079 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi) = N3.frac (-331747576242276081229168548335079) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-1202907180616351492749 : Int) * (275788175169 : Int) * (1594922932527800405899231834931200 : Int) = (-331747576239870266867935845349581 : Int) * 1450573956870175976200 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo) = N3.frac (-331747576239870266867935845349581) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((11231927901673510077445509375 : Int) * 1594922932527800405899231834931200 + (-331747576242276081229168548335079 : Int) * 62301677051867203355438743552) * (1594922932527800405899231834931200 : Int) = (-44210221959434223246563508335079 : Int) * 62301677051867203355438743552 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)) = N3.frac (-44210221959434223246563508335079) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (249206708207468813421754974208 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((44927711610789534928515703125 : Int) * 1594922932527800405899231834931200 + (-331747576239870266867935845349581 : Int) * 249206708207468813421754974208) * (1594922932527800405899231834931200 : Int) = (-44210221930817243325435345349581 : Int) * 249206708207468813421754974208 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)) = N3.frac (-44210221930817243325435345349581) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G024082E2.g.lo = N3.frac (-361365143303) (1099511627776) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G024082E2.g.hi = N3.frac (-180682571649) (549755813888) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G024082E2.l.lo = N3.frac (741837598881) (1099511627776) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G024082E2.l.hi = N3.frac (370918799441) (549755813888) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G024082E2.a.lo = N3.frac (-636052638647) (549755813888) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G024082E2.a.hi = N3.frac (-318026319323) (274877906944) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-6392967209730600000 : Int) * (370918799441 : Int) * (62301677051867203355438743552 : Int) = (-37051120660921153203759290625 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.hi) = N3.frac (-37051120660921153203759290625) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-6392967209730600000 : Int) * (741837598881 : Int) * (124603354103734406710877487104 : Int) = (-74102241321742416294866540625 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.lo) = N3.frac (-74102241321742416294866540625) (124603354103734406710877487104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-1202907180616351492749 : Int) * (-318026319323 : Int) * (398730733131950101474807958732800 : Int) = (382556143138625435788201193088927 : Int) * 1450573956870175976200 * 274877906944 := by decide +kernel
  have hBridge753 : (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.hi) = N3.frac (382556143138625435788201193088927) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-1202907180616351492749 : Int) * (-636052638647 : Int) * (797461466263900202949615917465600 : Int) = (765112286278453778757018737670603 : Int) * 1450573956870175976200 * 549755813888 := by decide +kernel
  have hBridge758 : (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.lo) = N3.frac (765112286278453778757018737670603) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-37051120660921153203759290625 : Int) * 398730733131950101474807958732800 + (382556143138625435788201193088927 : Int) * 62301677051867203355438743552) * (398730733131950101474807958732800 : Int) = (145428970908730055284141733088927 : Int) * 62301677051867203355438743552 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.hi)) = N3.frac (145428970908730055284141733088927) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (124603354103734406710877487104 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-74102241321742416294866540625 : Int) * 797461466263900202949615917465600 + (765112286278453778757018737670603 : Int) * 124603354103734406710877487104) * (797461466263900202949615917465600 : Int) = (290857941819302314469872877670603 : Int) * 124603354103734406710877487104 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.lo)) = N3.frac (290857941819302314469872877670603) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((409489451890751240160381029060637 : Int) * 318984586505560081179846366986240 - (116841458794730943955688317922157 : Int) * 1594922932527800405899231834931200) * (398730733131950101474807958732800 : Int) = (-43679460520725869904515140137537 : Int) * 1594922932527800405899231834931200 * 318984586505560081179846366986240 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))) = N3.frac (-43679460520725869904515140137537) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((81897890379014988936906582409227 : Int) * 1594922932527800405899231834931200 - (584207293959102267718720746625287 : Int) * 318984586505560081179846366986240) * (99682683282987525368701989683200 : Int) = (-10919865129001707689636739661197 : Int) * 318984586505560081179846366986240 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))) = N3.frac (-10919865129001707689636739661197) (99682683282987525368701989683200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (12460335410373440671087748710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-43679460520725869904515140137537 : Int) * (12460335410373440671087748710400000000000000 : Int) = (-101918741215027029777201993654253 : Int) * 93750000000 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)))) = N3.frac (-101918741215027029777201993654253) (12460335410373440671087748710400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (3115083852593360167771937177600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-10919865129001707689636739661197 : Int) * (3115083852593360167771937177600000000000000 : Int) = (-25479685301003984609152392542793 : Int) * 93750000000 * 99682683282987525368701989683200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)))) = N3.frac (-25479685301003984609152392542793) (3115083852593360167771937177600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (12460335410373440671087748710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (12460335410373440671087748710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 12460335410373440671087748710400000000000000 + (-101918741215027029777201993654253 : Int) * 1) * (12460335410373440671087748710400000000000000 : Int) = (-101918741215027029777201993654253 : Int) * 1 * 12460335410373440671087748710400000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) = N3.frac (-101918741215027029777201993654253) (12460335410373440671087748710400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (3115083852593360167771937177600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (3115083852593360167771937177600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 3115083852593360167771937177600000000000000 + (-25479685301003984609152392542793 : Int) * 1) * (3115083852593360167771937177600000000000000 : Int) = (-25479685301003984609152392542793 : Int) * 1 * 3115083852593360167771937177600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) = N3.frac (-25479685301003984609152392542793) (3115083852593360167771937177600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((584207293959102267718720746625287 : Int) * 199365366565975050737403979366400 - (89462349104772436618877809357983 : Int) * 1594922932527800405899231834931200) * (1594922932527800405899231834931200 : Int) = (-131491498879077225232301728238577 : Int) * 1594922932527800405899231834931200 * 199365366565975050737403979366400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))) = N3.frac (-131491498879077225232301728238577) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((116841458794730943955688317922157 : Int) * 797461466263900202949615917465600 - (357849396291945385263202065939183 : Int) * 318984586505560081179846366986240) * (1594922932527800405899231834931200 : Int) = (-131491498610236050747962542267581 : Int) * 318984586505560081179846366986240 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))) = N3.frac (-131491498610236050747962542267581) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-131491498879077225232301728238577 : Int) * (1 : Int) = (0 : Int) * 1 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-131491498610236050747962542267581 : Int) * (1 : Int) = (0 : Int) * 1 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (12460335410373440671087748710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (12460335410373440671087748710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-101918741215027029777201993654253 : Int) * 1 + (0 : Int) * 12460335410373440671087748710400000000000000) * (12460335410373440671087748710400000000000000 : Int) = (-101918741215027029777201993654253 : Int) * 12460335410373440671087748710400000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) = N3.frac (-101918741215027029777201993654253) (12460335410373440671087748710400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (3115083852593360167771937177600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (3115083852593360167771937177600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-25479685301003984609152392542793 : Int) * 1 + (0 : Int) * 3115083852593360167771937177600000000000000) * (3115083852593360167771937177600000000000000 : Int) = (-25479685301003984609152392542793 : Int) * 3115083852593360167771937177600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) = N3.frac (-25479685301003984609152392542793) (3115083852593360167771937177600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((357849396291945385263202065939183 : Int) * 398730733131950101474807958732800 - (201303131569968438591670794378399 : Int) * 797461466263900202949615917465600) * (159492293252780040589923183493120 : Int) = (-8951373369598298384027904563523 : Int) * 797461466263900202949615917465600 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))) = N3.frac (-8951373369598298384027904563523) (159492293252780040589923183493120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((89462349104772436618877809357983 : Int) * 797461466263900202949615917465600 - (402606263137455376560779117264049 : Int) * 199365366565975050737403979366400) * (797461466263900202949615917465600 : Int) = (-44756866718365630085267879832117 : Int) * 199365366565975050737403979366400 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))) = N3.frac (-44756866718365630085267879832117) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (797461466263900202949615917465600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-8951373369598298384027904563523 : Int) * (797461466263900202949615917465600000000000 : Int) = (-12854489195501369788796803658866890669773 : Int) * 15000000000 * 159492293252780040589923183493120 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)))) = N3.frac (-12854489195501369788796803658866890669773) (797461466263900202949615917465600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (3987307331319501014748079587328000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-44756866718365630085267879832117 : Int) * (3987307331319501014748079587328000000000000 : Int) = (-64272445791359520303542492094931945975867 : Int) * 15000000000 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)))) = N3.frac (-64272445791359520303542492094931945975867) (3987307331319501014748079587328000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (12460335410373440671087748710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (797461466263900202949615917465600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-101918741215027029777201993654253 : Int) * 797461466263900202949615917465600000000000 + (-12854489195501369788796803658866890669773 : Int) * 12460335410373440671087748710400000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-1606811150253021153319816695575977282955649 : Int) * 12460335410373440671087748710400000000000000 * 797461466263900202949615917465600000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) = N3.frac (-1606811150253021153319816695575977282955649) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (3115083852593360167771937177600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (3987307331319501014748079587328000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-25479685301003984609152392542793 : Int) * 3987307331319501014748079587328000000000000 + (-64272445791359520303542492094931945975867 : Int) * 3115083852593360167771937177600000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-1606811145599337937220689809866175210766051 : Int) * 3115083852593360167771937177600000000000000 * 3987307331319501014748079587328000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) = N3.frac (-1606811145599337937220689809866175210766051) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((402606263137455376560779117264049 : Int) * 159492293252780040589923183493120 - (85822897535777230616574999262809 : Int) * 797461466263900202949615917465600) * (199365366565975050737403979366400 : Int) = (-6627056135357694130523969762499 : Int) * 797461466263900202949615917465600 * 159492293252780040589923183493120 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))) = N3.frac (-6627056135357694130523969762499) (199365366565975050737403979366400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (49841341641493762684350994841600 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((201303131569968438591670794378399 : Int) * 49841341641493762684350994841600 - (26819655479815246823830349051331 : Int) * 398730733131950101474807958732800) * (398730733131950101474807958732800 : Int) = (-13254112268553535998971998032249 : Int) * 398730733131950101474807958732800 * 49841341641493762684350994841600 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))) = N3.frac (-13254112268553535998971998032249) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (24920670820746881342175497420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-6627056135357694130523969762499 : Int) * (24920670820746881342175497420800000000000000 : Int) = (-457132420375340233070577821313636246742657 : Int) * 375000000000 * 199365366565975050737403979366400 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)))) = N3.frac (-457132420375340233070577821313636246742657) (24920670820746881342175497420800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (49841341641493762684350994841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-13254112268553535998971998032249 : Int) * (49841341641493762684350994841600000000000000 : Int) = (-914264840601556520776636902166499697141907 : Int) * 375000000000 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)))) = N3.frac (-914264840601556520776636902166499697141907) (49841341641493762684350994841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (24920670820746881342175497420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-1606811150253021153319816695575977282955649 : Int) * 24920670820746881342175497420800000000000000 + (-457132420375340233070577821313636246742657 : Int) * 99682683282987525368701989683200000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-3435340831754382085602127980830522269926277 : Int) * 99682683282987525368701989683200000000000000 * 24920670820746881342175497420800000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) = N3.frac (-3435340831754382085602127980830522269926277) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (49841341641493762684350994841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (19936536656597505073740397936640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-1606811145599337937220689809866175210766051 : Int) * 49841341641493762684350994841600000000000000 + (-914264840601556520776636902166499697141907 : Int) * 99682683282987525368701989683200000000000000) * (19936536656597505073740397936640000000000000 : Int) = (-687068165360490195754792722839834921009973 : Int) * 99682683282987525368701989683200000000000000 * 49841341641493762684350994841600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) = N3.frac (-687068165360490195754792722839834921009973) (19936536656597505073740397936640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (49841341641493762684350994841600 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((26819655479815246823830349051331 : Int) * 398730733131950101474807958732800 - (220481168032547721013769040411291 : Int) * 49841341641493762684350994841600) * (398730733131950101474807958732800 : Int) = (-5923924194025746423126248000643 : Int) * 49841341641493762684350994841600 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))) = N3.frac (-5923924194025746423126248000643) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((85822897535777230616574999262809 : Int) * 797461466263900202949615917465600 - (440962336063253238125948669329833 : Int) * 159492293252780040589923183493120) * (199365366565975050737403979366400 : Int) = (-2961962096091771260768418253947 : Int) * 159492293252780040589923183493120 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))) = N3.frac (-2961962096091771260768418253947) (199365366565975050737403979366400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (996826832829875253687019896832000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-5923924194025746423126248000643 : Int) * (996826832829875253687019896832000000000000 : Int) = (-10301869721421657875317503818202720302397 : Int) * 7500000000 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)))) = N3.frac (-10301869721421657875317503818202720302397) (996826832829875253687019896832000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (498413416414937626843509948416000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-2961962096091771260768418253947 : Int) * (498413416414937626843509948416000000000000 : Int) = (-5150934859109006904418675690907551718213 : Int) * 7500000000 * 199365366565975050737403979366400 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)))) = N3.frac (-5150934859109006904418675690907551718213) (498413416414937626843509948416000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (996826832829875253687019896832000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-3435340831754382085602127980830522269926277 : Int) * 996826832829875253687019896832000000000000 + (-10301869721421657875317503818202720302397 : Int) * 99682683282987525368701989683200000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-4465527803896547873133878362650794300165977 : Int) * 99682683282987525368701989683200000000000000 * 996826832829875253687019896832000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))))) = N3.frac (-4465527803896547873133878362650794300165977) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (19936536656597505073740397936640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (498413416414937626843509948416000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (19936536656597505073740397936640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-687068165360490195754792722839834921009973 : Int) * 498413416414937626843509948416000000000000 + (-5150934859109006904418675690907551718213 : Int) * 19936536656597505073740397936640000000000000) * (19936536656597505073740397936640000000000000 : Int) = (-893105559724850471931539750476136989738493 : Int) * 19936536656597505073740397936640000000000000 * 498413416414937626843509948416000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))))) = N3.frac (-893105559724850471931539750476136989738493) (19936536656597505073740397936640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((440962336063253238125948669329833 : Int) * 199365366565975050737403979366400 - (110414875521608947908462675554889 : Int) * 797461466263900202949615917465600) * (797461466263900202949615917465600 : Int) = (-697166023182553507902032889723 : Int) * 797461466263900202949615917465600 * 199365366565975050737403979366400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo))) = N3.frac (-697166023182553507902032889723) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((220481168032547721013769040411291 : Int) * 398730733131950101474807958732800 - (220829751041375691915335939617029 : Int) * 398730733131950101474807958732800) * (199365366565975050737403979366400 : Int) = (-174291504413985450783449602869 : Int) * 398730733131950101474807958732800 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi))) = N3.frac (-174291504413985450783449602869) (199365366565975050737403979366400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (24920670820746881342175497420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-697166023182553507902032889723 : Int) * (24920670820746881342175497420800000000000000 : Int) = (-18687465890593089021459674938406827421971 : Int) * 93750000000 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)))) = N3.frac (-18687465890593089021459674938406827421971) (24920670820746881342175497420800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (6230167705186720335543874355200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-174291504413985450783449602869 : Int) * (6230167705186720335543874355200000000000000 : Int) = (-4671866435613203028975863309763705430813 : Int) * 93750000000 * 199365366565975050737403979366400 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)))) = N3.frac (-4671866435613203028975863309763705430813) (6230167705186720335543874355200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (24920670820746881342175497420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-4465527803896547873133878362650794300165977 : Int) * 24920670820746881342175497420800000000000000 + (-18687465890593089021459674938406827421971 : Int) * 99682683282987525368701989683200000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-4540277667458920229219717062404421609853861 : Int) * 99682683282987525368701989683200000000000000 * 24920670820746881342175497420800000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo))))) = N3.frac (-4540277667458920229219717062404421609853861) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (19936536656597505073740397936640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (6230167705186720335543874355200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-893105559724850471931539750476136989738493 : Int) * 6230167705186720335543874355200000000000000 + (-4671866435613203028975863309763705430813 : Int) * 19936536656597505073740397936640000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-4540277661594063608121312565336904235585473 : Int) * 19936536656597505073740397936640000000000000 * 6230167705186720335543874355200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi))))) = N3.frac (-4540277661594063608121312565336904235585473) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((220829751041375691915335939617029 : Int) * 99682683282987525368701989683200 - (54273687177239108966456900546973 : Int) * 398730733131950101474807958732800) * (398730733131950101474807958732800 : Int) = (3735002332419256049508337429137 : Int) * 398730733131950101474807958732800 * 99682683282987525368701989683200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo))) = N3.frac (3735002332419256049508337429137) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (199365366565975050737403979366400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((110414875521608947908462675554889 : Int) * 159492293252780040589923183493120 - (86837899477012955372574476576607 : Int) * 199365366565975050737403979366400) * (797461466263900202949615917465600 : Int) = (7470004701371014770978319336521 : Int) * 199365366565975050737403979366400 * 159492293252780040589923183493120 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi))) = N3.frac (7470004701371014770978319336521) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (12460335410373440671087748710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (3735002332419256049508337429137 : Int) * (12460335410373440671087748710400000000000000 : Int) = (116718822886856750769662459310695137523621 : Int) * 93750000000 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)))) = N3.frac (116718822886856750769662459310695137523621) (12460335410373440671087748710400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (24920670820746881342175497420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (7470004701371014770978319336521 : Int) * (24920670820746881342175497420800000000000000 : Int) = (233437646915354210025948807675955143554493 : Int) * 93750000000 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)))) = N3.frac (233437646915354210025948807675955143554493) (24920670820746881342175497420800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (12460335410373440671087748710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-4540277667458920229219717062404421609853861 : Int) * 12460335410373440671087748710400000000000000 + (116718822886856750769662459310695137523621 : Int) * 99682683282987525368701989683200000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-3606527084364066223062417387918860509664893 : Int) * 99682683282987525368701989683200000000000000 * 12460335410373440671087748710400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo))))) = N3.frac (-3606527084364066223062417387918860509664893) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (24920670820746881342175497420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-4540277661594063608121312565336904235585473 : Int) * 24920670820746881342175497420800000000000000 + (233437646915354210025948807675955143554493 : Int) * 99682683282987525368701989683200000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-3606527073932646768017517334633083661367501 : Int) * 99682683282987525368701989683200000000000000 * 24920670820746881342175497420800000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi))))) = N3.frac (-3606527073932646768017517334633083661367501) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (159492293252780040589923183493120 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((86837899477012955372574476576607 : Int) * 1594922932527800405899231834931200 - (841799885693961725437195243026861 : Int) * 159492293252780040589923183493120) * (1594922932527800405899231834931200 : Int) = (26579109076167828288549522739209 : Int) * 159492293252780040589923183493120 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))) = N3.frac (26579109076167828288549522739209) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((54273687177239108966456900546973 : Int) * 1594922932527800405899231834931200 - (841799885690277317634016420041363 : Int) * 99682683282987525368701989683200) * (318984586505560081179846366986240 : Int) = (5315821829109685165858797742041 : Int) * 99682683282987525368701989683200 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))) = N3.frac (5315821829109685165858797742041) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (49841341641493762684350994841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (26579109076167828288549522739209 : Int) * (49841341641493762684350994841600000000000000 : Int) = (830597158621384930991783309504098075753597 : Int) * 93750000000 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo)))) = N3.frac (830597158621384930991783309504098075753597) (49841341641493762684350994841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (9968268328298752536870198968320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (5315821829109685165858797742041 : Int) * (9968268328298752536870198968320000000000000 : Int) = (166119432157905720823384201050161650752653 : Int) * 93750000000 * 318984586505560081179846366986240 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi)))) = N3.frac (166119432157905720823384201050161650752653) (9968268328298752536870198968320000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (49841341641493762684350994841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-3606527084364066223062417387918860509664893 : Int) * 49841341641493762684350994841600000000000000 + (830597158621384930991783309504098075753597 : Int) * 99682683282987525368701989683200000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-1945332767121296361078850768910664358157699 : Int) * 99682683282987525368701989683200000000000000 * 49841341641493762684350994841600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))))) = N3.frac (-1945332767121296361078850768910664358157699) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (9968268328298752536870198968320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-3606527073932646768017517334633083661367501 : Int) * 9968268328298752536870198968320000000000000 + (166119432157905720823384201050161650752653 : Int) * 99682683282987525368701989683200000000000000) * (99682683282987525368701989683200000000000000 : Int) = (-1945332752353589559783675324131467153840971 : Int) * 99682683282987525368701989683200000000000000 * 9968268328298752536870198968320000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))))) = N3.frac (-1945332752353589559783675324131467153840971) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-1194001022029237853262602486276757 : Int) * 1594922932527800405899231834931200 - (-1039030656969828504504449741102247 : Int) * 797461466263900202949615917465600) * (1594922932527800405899231834931200 : Int) = (-1348971387088647202020755231451267 : Int) * 797461466263900202949615917465600 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo))) = N3.frac (-1348971387088647202020755231451267) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-149250127753424456170126634348001 : Int) * 318984586505560081179846366986240 - (-207806131394702582461525712817549 : Int) * 99682683282987525368701989683200) * (1594922932527800405899231834931200 : Int) = (-1348971387081278386414397585480271 : Int) * 99682683282987525368701989683200 * 318984586505560081179846366986240 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi))) = N3.frac (-1348971387081278386414397585480271) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-1348971387088647202020755231451267 : Int) * (99682683282987525368701989683200000000000000 : Int) = (-65609085347249328065791531589990902652777399 : Int) * 187500000000 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)))) = N3.frac (-65609085347249328065791531589990902652777399) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-1348971387081278386414397585480271 : Int) * (99682683282987525368701989683200000000000000 : Int) = (-65609085346890935547867879656430439563944787 : Int) * 187500000000 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)))) = N3.frac (-65609085346890935547867879656430439563944787) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 99682683282987525368701989683200000000000000 + (-65609085347249328065791531589990902652777399 : Int) * 1) * (99682683282987525368701989683200000000000000 : Int) = (-65609085347249328065791531589990902652777399 : Int) * 1 * 99682683282987525368701989683200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo))))) = N3.frac (-65609085347249328065791531589990902652777399) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 99682683282987525368701989683200000000000000 + (-65609085346890935547867879656430439563944787 : Int) * 1) * (99682683282987525368701989683200000000000000 : Int) = (-65609085346890935547867879656430439563944787 : Int) * 1 * 99682683282987525368701989683200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi))))) = N3.frac (-65609085346890935547867879656430439563944787) (99682683282987525368701989683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-3156705848295786115718715884513481 : Int) * 99682683282987525368701989683200 - (-149250127753424456170126634348001 : Int) * 1594922932527800405899231834931200) * (318984586505560081179846366986240 : Int) = (-153740760848198963399337946989093 : Int) * 1594922932527800405899231834931200 * 99682683282987525368701989683200 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo))) = N3.frac (-153740760848198963399337946989093) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-3156705848292101707915537061527983 : Int) * 797461466263900202949615917465600 - (-1194001022029237853262602486276757 : Int) * 1594922932527800405899231834931200) * (1594922932527800405899231834931200 : Int) = (-768703804233626001390332088974469 : Int) * 1594922932527800405899231834931200 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi))) = N3.frac (-768703804233626001390332088974469) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (31898458650556008117984636698624000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-153740760848198963399337946989093 : Int) * (31898458650556008117984636698624000000000000 : Int) = (-3341702391730515749228498156777724665098011 : Int) * 300000000000 * 318984586505560081179846366986240 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)))) = N3.frac (-3341702391730515749228498156777724665098011) (31898458650556008117984636698624000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (159492293252780040589923183493120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-768703804233626001390332088974469 : Int) * (159492293252780040589923183493120000000000000 : Int) = (-16708511958492410495379765583820761547263163 : Int) * 300000000000 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)))) = N3.frac (-16708511958492410495379765583820761547263163) (159492293252780040589923183493120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (31898458650556008117984636698624000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-65609085347249328065791531589990902652777399 : Int) * 31898458650556008117984636698624000000000000 + (-3341702391730515749228498156777724665098011 : Int) * 99682683282987525368701989683200000000000000) * (797461466263900202949615917465600000000000000 : Int) = (-608415242571257518257044706639370337849669467 : Int) * 99682683282987525368701989683200000000000000 * 31898458650556008117984636698624000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo))))) = N3.frac (-608415242571257518257044706639370337849669467) (797461466263900202949615917465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (159492293252780040589923183493120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-65609085346890935547867879656430439563944787 : Int) * 159492293252780040589923183493120000000000000 + (-16708511958492410495379765583820761547263163 : Int) * 99682683282987525368701989683200000000000000) * (797461466263900202949615917465600000000000000 : Int) = (-608415242567589536859841865170547324247874111 : Int) * 99682683282987525368701989683200000000000000 * 159492293252780040589923183493120000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi))))) = N3.frac (-608415242567589536859841865170547324247874111) (797461466263900202949615917465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-3671087819904648607063314474911229 : Int) * 1594922932527800405899231834931200 - (-3156705848292101707915537061527983 : Int) * 1594922932527800405899231834931200) * (797461466263900202949615917465600 : Int) = (-257190985806273449573888706691623 : Int) * 1594922932527800405899231834931200 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo))) = N3.frac (-257190985806273449573888706691623) (797461466263900202949615917465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (31898458650556008117984636698624 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-3671087819900964199260135651925731 : Int) * 1594922932527800405899231834931200 - (-3156705848295786115718715884513481 : Int) * 1594922932527800405899231834931200) * (31898458650556008117984636698624 : Int) = (-10287639432103561670828395348245 : Int) * 1594922932527800405899231834931200 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi))) = N3.frac (-10287639432103561670828395348245) (31898458650556008117984636698624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (398730733131950101474807958732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-257190985806273449573888706691623 : Int) * (398730733131950101474807958732800000000000000 : Int) = (-573324638843147675669283878425867017259947 : Int) * 500000000000 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)))) = N3.frac (-573324638843147675669283878425867017259947) (398730733131950101474807958732800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (31898458650556008117984636698624 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (3189845865055600811798463669862400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-10287639432103561670828395348245 : Int) * (3189845865055600811798463669862400000000000 : Int) = (-4586597110679475781450344960706990545261 : Int) * 500000000000 * 31898458650556008117984636698624 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)))) = N3.frac (-4586597110679475781450344960706990545261) (3189845865055600811798463669862400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (398730733131950101474807958732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-608415242571257518257044706639370337849669467 : Int) * 398730733131950101474807958732800000000000000 + (-573324638843147675669283878425867017259947 : Int) * 797461466263900202949615917465600000000000000) * (797461466263900202949615917465600000000000000 : Int) = (-609561891848943813608383274396222071884189361 : Int) * 797461466263900202949615917465600000000000000 * 398730733131950101474807958732800000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo))))) = N3.frac (-609561891848943813608383274396222071884189361) (797461466263900202949615917465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (3189845865055600811798463669862400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-608415242567589536859841865170547324247874111 : Int) * 3189845865055600811798463669862400000000000 + (-4586597110679475781450344960706990545261 : Int) * 797461466263900202949615917465600000000000000) * (797461466263900202949615917465600000000000000 : Int) = (-609561891845259405805204451410724071884189361 : Int) * 797461466263900202949615917465600000000000000 * 3189845865055600811798463669862400000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi))))) = N3.frac (-609561891845259405805204451410724071884189361) (797461466263900202949615917465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-253335644670322769636730318542901 : Int) * 1594922932527800405899231834931200 - (-3671087819900964199260135651925731 : Int) * 99682683282987525368701989683200) * (318984586505560081179846366986240 : Int) = (-76456498964840022985509888952137 : Int) * 99682683282987525368701989683200 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo))) = N3.frac (-76456498964840022985509888952137) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-2026685157224889399985477886850459 : Int) * 1594922932527800405899231834931200 - (-3671087819904648607063314474911229 : Int) * 797461466263900202949615917465600) * (1594922932527800405899231834931200 : Int) = (-382282494545130192907641298789689 : Int) * 797461466263900202949615917465600 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi))) = N3.frac (-382282494545130192907641298789689) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-76456498964840022985509888952137 : Int) * (1 : Int) = (0 : Int) * 1 * 318984586505560081179846366986240 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-382282494545130192907641298789689 : Int) * (1 : Int) = (0 : Int) * 1 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-609561891848943813608383274396222071884189361 : Int) * 1 + (0 : Int) * 797461466263900202949615917465600000000000000) * (797461466263900202949615917465600000000000000 : Int) = (-609561891848943813608383274396222071884189361 : Int) * 797461466263900202949615917465600000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo))))) = N3.frac (-609561891848943813608383274396222071884189361) (797461466263900202949615917465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-609561891845259405805204451410724071884189361 : Int) * 1 + (0 : Int) * 797461466263900202949615917465600000000000000) * (797461466263900202949615917465600000000000000 : Int) = (-609561891845259405805204451410724071884189361 : Int) * 797461466263900202949615917465600000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi))))) = N3.frac (-609561891845259405805204451410724071884189361) (797461466263900202949615917465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((409489451890751240160381029060637 : Int) * 1594922932527800405899231834931200 - (841799885693961725437195243026861 : Int) * 1594922932527800405899231834931200) * (99682683282987525368701989683200 : Int) = (-27019402112700655329800888372889 : Int) * 1594922932527800405899231834931200 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))) = N3.frac (-27019402112700655329800888372889) (99682683282987525368701989683200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((81897890379014988936906582409227 : Int) * 1594922932527800405899231834931200 - (841799885690277317634016420041363 : Int) * 318984586505560081179846366986240) * (398730733131950101474807958732800 : Int) = (-108077608448800593237370876998807 : Int) * 318984586505560081179846366986240 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))) = N3.frac (-108077608448800593237370876998807) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (797461466263900202949615917465600 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-44210221959434223246563508335079 : Int) * 797461466263900202949615917465600 - (290857941819302314469872877670603 : Int) * 1594922932527800405899231834931200) * (318984586505560081179846366986240 : Int) = (-125185221119607770437261852735257 : Int) * 1594922932527800405899231834931200 * 797461466263900202949615917465600 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.lo))) = N3.frac (-125185221119607770437261852735257) (318984586505560081179846366986240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-44210221930817243325435345349581 : Int) * 398730733131950101474807958732800 - (145428970908730055284141733088927 : Int) * 1594922932527800405899231834931200) * (1594922932527800405899231834931200 : Int) = (-625926105565737464462002277705289 : Int) * 1594922932527800405899231834931200 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.hi))) = N3.frac (-625926105565737464462002277705289) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (99682683282987525368701989683200 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-27019402112700655329800888372889 : Int) * 318984586505560081179846366986240 + (-125185221119607770437261852735257 : Int) * 99682683282987525368701989683200) * (1594922932527800405899231834931200 : Int) = (-1058236539401249337463123477642509 : Int) * 99682683282987525368701989683200 * 318984586505560081179846366986240 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.lo)))) = N3.frac (-1058236539401249337463123477642509) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-108077608448800593237370876998807 : Int) * 1594922932527800405899231834931200 + (-625926105565737464462002277705289 : Int) * 398730733131950101474807958732800) * (1594922932527800405899231834931200 : Int) = (-1058236539360939837411485785700517 : Int) * 398730733131950101474807958732800 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.hi)))) = N3.frac (-1058236539360939837411485785700517) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (2376620370936096319406080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-6392967209730600000 : Int) * (157148464642155793327314923 : Int) * (2376620370936096319406080000000000000000 : Int) = (-5023224907584052870392321646801480948719 : Int) * 7252869784350879881 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G024082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-5023224907584052870392321646801480948719) (2376620370936096319406080000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (19012962967488770555248640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-6392967209730600000 : Int) * (1257187716482548928405104471 : Int) * (19012962967488770555248640000000000000000 : Int) = (-40185799239745127328470358992075303827563 : Int) * 7252869784350879881 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G024082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-40185799239745127328470358992075303827563) (19012962967488770555248640000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (318984586505560081179846366986240 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-207806131394702582461525712817549 : Int) * 1594922932527800405899231834931200 - (-44210221930817243325435345349581 : Int) * 318984586505560081179846366986240) * (398730733131950101474807958732800 : Int) = (-248705108760673917245548304684541 : Int) * 318984586505560081179846366986240 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo))) = N3.frac (-248705108760673917245548304684541) (398730733131950101474807958732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (24920670820746881342175497420800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-1039030656969828504504449741102247 : Int) * 1594922932527800405899231834931200 - (-44210221959434223246563508335079 : Int) * 1594922932527800405899231834931200) * (24920670820746881342175497420800 : Int) = (-15544069297037410644654472386987 : Int) * 1594922932527800405899231834931200 * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi))) = N3.frac (-15544069297037410644654472386987) (24920670820746881342175497420800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (2376620370936096319406080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (398730733131950101474807958732800 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (2433659259838562631071825920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-5023224907584052870392321646801480948719 : Int) * 398730733131950101474807958732800 + (-248705108760673917245548304684541 : Int) * 2376620370936096319406080000000000000000) * (2433659259838562631071825920000000000000000 : Int) = (-6661757822704167778719898405659073180941381 : Int) * 2376620370936096319406080000000000000000 * 398730733131950101474807958732800 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)))) = N3.frac (-6661757822704167778719898405659073180941381) (2433659259838562631071825920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (19012962967488770555248640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (24920670820746881342175497420800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (152103703739910164441989120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-40185799239745127328470358992075303827563 : Int) * 24920670820746881342175497420800 + (-15544069297037410644654472386987 : Int) * 19012962967488770555248640000000000000000) * (152103703739910164441989120000000000000000 : Int) = (-416359863748511620706952766876708631792379 : Int) * 19012962967488770555248640000000000000000 * 24920670820746881342175497420800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)))) = N3.frac (-416359863748511620706952766876708631792379) (152103703739910164441989120000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (2433659259838562631071825920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (2433659259838562631071825920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-6661757822704167778719898405659073180941381 : Int) * 1 + (0 : Int) * 2433659259838562631071825920000000000000000) * (2433659259838562631071825920000000000000000 : Int) = (-6661757822704167778719898405659073180941381 : Int) * 2433659259838562631071825920000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)))) + (0 : Rat)) = N3.frac (-6661757822704167778719898405659073180941381) (2433659259838562631071825920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (152103703739910164441989120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (152103703739910164441989120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-416359863748511620706952766876708631792379 : Int) * 1 + (0 : Int) * 152103703739910164441989120000000000000000) * (152103703739910164441989120000000000000000 : Int) = (-416359863748511620706952766876708631792379 : Int) * 152103703739910164441989120000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)))) + (0 : Rat)) = N3.frac (-416359863748511620706952766876708631792379) (152103703739910164441989120000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (152103703739910164441989120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (9734637039354250524287303680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-1058236539401249337463123477642509 : Int) * 152103703739910164441989120000000000000000 - (-416359863748511620706952766876708631792379 : Int) * 1594922932527800405899231834931200) * (9734637039354250524287303680000000000000000 : Int) = (20188068026723290249517905073013960589009131 : Int) * 1594922932527800405899231834931200 * 152103703739910164441989120000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.lo)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)))) + (0 : Rat))) = N3.frac (20188068026723290249517905073013960589009131) (9734637039354250524287303680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (2433659259838562631071825920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (9734637039354250524287303680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-1058236539360939837411485785700517 : Int) * 2433659259838562631071825920000000000000000 - (-6661757822704167778719898405659073180941381 : Int) * 1594922932527800405899231834931200) * (9734637039354250524287303680000000000000000 : Int) = (20188068037881247302553630575147785643687399 : Int) * 1594922932527800405899231834931200 * 2433659259838562631071825920000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.hi)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)))) + (0 : Rat))) = N3.frac (20188068037881247302553630575147785643687399) (9734637039354250524287303680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (49841341641493762684350994841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-1945332767121296361078850768910664358157699 : Int) * (49841341641493762684350994841600000000000000 : Int) = (-1945332767121296361078850768910664358157699 : Int) * 1 * 99682683282987525368701989683200000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo)))))) = N3.frac (-1945332767121296361078850768910664358157699) (49841341641493762684350994841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (99682683282987525368701989683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (49841341641493762684350994841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-1945332752353589559783675324131467153840971 : Int) * (49841341641493762684350994841600000000000000 : Int) = (-1945332752353589559783675324131467153840971 : Int) * 1 * 99682683282987525368701989683200000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi)))))) = N3.frac (-1945332752353589559783675324131467153840971) (49841341641493762684350994841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (9734637039354250524287303680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (49841341641493762684350994841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (1246033541037344067108774871040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((20188068026723290249517905073013960589009131 : Int) * 49841341641493762684350994841600000000000000 - (-1945332752353589559783675324131467153840971 : Int) * 9734637039354250524287303680000000000000000) * (1246033541037344067108774871040000000000000000 : Int) = (2632706026229420890932883732449073634239193043 : Int) * 9734637039354250524287303680000000000000000 * 49841341641493762684350994841600000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.lo)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))))))) = N3.frac (2632706026229420890932883732449073634239193043) (1246033541037344067108774871040000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (9734637039354250524287303680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (49841341641493762684350994841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (1246033541037344067108774871040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((20188068037881247302553630575147785643687399 : Int) * 49841341641493762684350994841600000000000000 - (-1945332767121296361078850768910664358157699 : Int) * 9734637039354250524287303680000000000000000) * (1246033541037344067108774871040000000000000000 : Int) = (2632706028026832063753835982841683171345929547 : Int) * 9734637039354250524287303680000000000000000 * 49841341641493762684350994841600000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.hi)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))))))) = N3.frac (2632706028026832063753835982841683171345929547) (1246033541037344067108774871040000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (1246033541037344067108774871040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((2632706026229420890932883732449073634239193043 : Int) * 797461466263900202949615917465600000000000000 - (-609561891845259405805204451410724071884189361 : Int) * 1246033541037344067108774871040000000000000000) * (19936536656597505073740397936640000000000000000 : Int) = (57362343715802219400056251004453279944931822713 : Int) * 1246033541037344067108774871040000000000000000 * 797461466263900202949615917465600000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.lo)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)))))) = N3.frac (57362343715802219400056251004453279944931822713) (19936536656597505073740397936640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (1246033541037344067108774871040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (797461466263900202949615917465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((2632706028026832063753835982841683171345929547 : Int) * 797461466263900202949615917465600000000000000 - (-609561891848943813608383274396222071884189361 : Int) * 1246033541037344067108774871040000000000000000) * (19936536656597505073740397936640000000000000000 : Int) = (57362343744652908360270957585372482538639606777 : Int) * 1246033541037344067108774871040000000000000000 * 797461466263900202949615917465600000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.hi)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)))))) = N3.frac (57362343744652908360270957585372482538639606777) (19936536656597505073740397936640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (60170460763 : Int) * (274877906944 : Int) = (60170460763 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G024082FS48.d.lo) = N3.frac (60170460763) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (30085230601 : Int) * (137438953472 : Int) = (30085230601 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G024082FS48.d.hi) = N3.frac (30085230601) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((57362343715802219400056251004453279944931822713 : Int) * 137438953472 - (30085230601 : Int) * 19936536656597505073740397936640000000000000000) * (19936536656597505073740397936640000000000000000 : Int) = (52998258516177792153713522234833279944931822713 : Int) * 19936536656597505073740397936640000000000000000 * 137438953472 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.lo)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G024082FS48.d.hi)) = N3.frac (52998258516177792153713522234833279944931822713) (19936536656597505073740397936640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((57362343744652908360270957585372482538639606777 : Int) * 274877906944 - (60170460763 : Int) * 19936536656597505073740397936640000000000000000) * (19936536656597505073740397936640000000000000000 : Int) = (52998258576868579467228591493342482538639606777 : Int) * 19936536656597505073740397936640000000000000000 * 274877906944 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.hi)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G024082FS48.d.lo)) = N3.frac (52998258576868579467228591493342482538639606777) (19936536656597505073740397936640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G024082D.lo = N3.frac (52998258516177792153713522234833279944931822713) (19936536656597505073740397936640000000000000000) := by simp only [q11EdgeS005G024082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G024082D.hi = N3.frac (52998258576868579467228591493342482538639606777) (19936536656597505073740397936640000000000000000) := by simp only [q11EdgeS005G024082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (52998258516177792153713522234833279944931822713 : Int) * 19936536656597505073740397936640000000000000000 = (52998258516177792153713522234833279944931822713 : Int) * 19936536656597505073740397936640000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.lo)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G024082FS48.d.hi)) = q11EdgeS005G024082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (19936536656597505073740397936640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (52998258576868579467228591493342482538639606777 : Int) * 19936536656597505073740397936640000000000000000 = (52998258576868579467228591493342482538639606777 : Int) * 19936536656597505073740397936640000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E2.l.hi) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E2.a.hi)))) - (((q11EdgeS005G024082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * q11EdgeS005G024082E0.l.lo) + (q11EdgeS005G024082Yp * q11EdgeS005G024082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 0 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 5 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 6 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 7 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082PE.getD 8 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 0 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 1 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 2 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 4 dflt).l.hi) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G024082Xp * (q11EdgeS005G024082FE.getD 3 dflt).l.lo) + (q11EdgeS005G024082Yp * (q11EdgeS005G024082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G024082FS48.d.lo)) = q11EdgeS005G024082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G024082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G024082C q11LiteralS005G024082S = q11EdgeS005G024082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G024082C q11LiteralS005G024082S q11EdgeS005G024082X q11EdgeS005G024082Y q11EdgeS005G024082PE q11EdgeS005G024082FE q11EdgeS005G024082E0 q11EdgeS005G024082E2 q11LiteralS005G024082FS48 q11EdgeS005G024082W
    q11EdgeS005G024082X_exact q11EdgeS005G024082Y_exact q11EdgeS005G024082PE_exact q11EdgeS005G024082FE_exact q11EdgeS005G024082E0_exact q11EdgeS005G024082E2_exact q11LiteralS005G024082FS48_exact q11EdgeS005G024082WCore_exact
theorem q11EdgeS005G024082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G024082C q11LiteralS005G024082S = (q11EdgeS005G024082W, q11EdgeS005G024082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G024082C q11LiteralS005G024082S q11EdgeS005G024082X q11EdgeS005G024082Y q11EdgeS005G024082Xp q11EdgeS005G024082Yp q11EdgeS005G024082PE q11EdgeS005G024082FE q11EdgeS005G024082E0 q11EdgeS005G024082E2 q11LiteralS005G024082FS48 q11EdgeS005G024082W q11EdgeS005G024082D
    q11EdgeS005G024082X_exact q11EdgeS005G024082Y_exact q11EdgeS005G024082Xp_exact q11EdgeS005G024082Yp_exact q11EdgeS005G024082PE_exact q11EdgeS005G024082FE_exact q11EdgeS005G024082E0_exact q11EdgeS005G024082E2_exact q11LiteralS005G024082FS48_exact q11EdgeS005G024082WCore_exact q11EdgeS005G024082DCore_exact
def q11EdgeS005G024082TAtanMagnitude : Rat := ((2500573891 : Rat) / 1000000000)
def q11EdgeS005G024082TAtanReduced : Rat := ((1000000000 : Rat) / 2500573891)
def q11EdgeS005G024082TAtanRatio : Rat := ((-500573891 : Rat) / 6001147782)
def q11EdgeS005G024082TAtanDown : Rat := ((-91713591085 : Rat) / 1099511627776)
def q11EdgeS005G024082TAtanUp : Rat := ((-22928397771 : Rat) / 274877906944)
def q11EdgeS005G024082TAtanIndex : Nat := 2
theorem q11EdgeS005G024082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G024082T = q11EdgeS005G024082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G024082T = N3.frac (2500573891) (1000000000) := by simp only [q11LiteralS005G024082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (2500573891 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G024082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082TAtanMagnitude = N3.frac (2500573891) (1000000000) := by simp only [q11EdgeS005G024082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500573891 : Int) * 1000000000 = (2500573891 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G024082T = q11EdgeS005G024082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G024082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082TAtanMagnitude = q11EdgeS005G024082TAtanReduced := by
  have hBridge1 : q11EdgeS005G024082TAtanMagnitude = N3.frac (2500573891) (1000000000) := by simp only [q11EdgeS005G024082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G024082TAtanReduced = N3.frac (1000000000) (2500573891) := by simp only [q11EdgeS005G024082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (2500573891 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G024082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (2500573891 : Int) = (1000000000 : Int) * 1 * (2500573891 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G024082TAtanMagnitude) = N3.frac (1000000000) (2500573891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G024082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G024082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G024082TAtanMagnitude) = N3.frac (1000000000) (2500573891) := hBridge14.trans hBridge13
  have hInt16 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 2500573891 = (1000000000 : Int) * 2500573891 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G024082TAtanMagnitude) = q11EdgeS005G024082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G024082TAtanIndex_exact : atIdx q11EdgeS005G024082TAtanReduced = q11EdgeS005G024082TAtanIndex := by
  have hBridge1 : q11EdgeS005G024082TAtanReduced = N3.frac (1000000000) (2500573891) := by simp only [q11EdgeS005G024082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (2500573891 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 2500573891 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (2500573891 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 2500573891 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (2500573891 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1000000000 : Int) * 8 < (5 : Int) * 2500573891 := by decide +kernel
  have hBridge37 : q11EdgeS005G024082TAtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge25] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_pos hBridge37, q11EdgeS005G024082TAtanIndex]
theorem q11EdgeS005G024082TAtanRatio_exact : (q11EdgeS005G024082TAtanReduced - (q11EdgeS005G024082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082TAtanReduced * ((q11EdgeS005G024082TAtanIndex : Rat) / 4)) = q11EdgeS005G024082TAtanRatio := by
  have hBridge1 : q11EdgeS005G024082TAtanReduced = N3.frac (1000000000) (2500573891) := by simp only [q11EdgeS005G024082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G024082TAtanRatio = N3.frac (-500573891) (6001147782) := by simp only [q11EdgeS005G024082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge5 : (q11EdgeS005G024082TAtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G024082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G024082TAtanIndex : Rat) = N3.frac (2) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G024082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5001147782 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 2 - (1 : Int) * 2500573891) * (5001147782 : Int) = (-500573891 : Int) * 2500573891 * 2 := by decide +kernel
  have hBridge18 : (q11EdgeS005G024082TAtanReduced - ((q11EdgeS005G024082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-500573891) (5001147782) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (1 : Int) * (2500573891 : Int) = (500000000 : Int) * 2500573891 * 2 := by decide +kernel
  have hBridge23 : (q11EdgeS005G024082TAtanReduced * ((q11EdgeS005G024082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (500000000) (2500573891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2500573891 + (500000000 : Int) * 1) * (2500573891 : Int) = (3000573891 : Int) * 1 * 2500573891 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G024082TAtanReduced * ((q11EdgeS005G024082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (3000573891) (2500573891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5001147782 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2500573891 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6001147782 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3000573891 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-500573891 : Int) * 2500573891 * (6001147782 : Int) = (-500573891 : Int) * 5001147782 * (3000573891 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G024082TAtanReduced - ((q11EdgeS005G024082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082TAtanReduced * ((q11EdgeS005G024082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-500573891) (6001147782) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (6001147782 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6001147782 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-500573891 : Int) * 6001147782 = (-500573891 : Int) * 6001147782 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082TAtanReduced - ((q11EdgeS005G024082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082TAtanReduced * ((q11EdgeS005G024082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082TAtanDown_exact : rdn q11EdgeS005G024082TAtanRatio = q11EdgeS005G024082TAtanDown := by
  have hBridge1 : q11EdgeS005G024082TAtanRatio = N3.frac (-500573891) (6001147782) := by simp only [q11EdgeS005G024082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (6001147782 : Nat) := by decide +kernel
  have hInt3 : (-91713591085 : Int) * 6001147782 ≤ (-500573891 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-500573891 : Int) * 1099511627776 < ((-91713591085 : Int)+1) * 6001147782 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G024082TAtanRatio * (1099511627776 : Rat)⌋ = (-91713591085 : Int) := N3.floor_mul (-91713591085 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G024082TAtanRatio) = N3.frac (-91713591085) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-91713591085 : Int) * 1099511627776 = (-91713591085 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G024082TAtanRatio) = q11EdgeS005G024082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G024082TAtanUp_exact : rup q11EdgeS005G024082TAtanRatio = q11EdgeS005G024082TAtanUp := by
  have hBridge1 : q11EdgeS005G024082TAtanRatio = N3.frac (-500573891) (6001147782) := by simp only [q11EdgeS005G024082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G024082TAtanRatio) = N3.frac (500573891) (6001147782) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-500573891) (6001147782))
  have hInt3 : 0 < (6001147782 : Nat) := by decide +kernel
  have hInt4 : (91713591084 : Int) * 6001147782 ≤ (500573891 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (500573891 : Int) * 1099511627776 < ((91713591084 : Int)+1) * 6001147782 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G024082TAtanRatio) * (1099511627776 : Rat)⌋ = (91713591084 : Int) := N3.floor_mul (91713591084 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G024082TAtanRatio) = N3.frac (-91713591084) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082TAtanUp = N3.frac (-22928397771) (274877906944) := by simp only [q11EdgeS005G024082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-91713591084 : Int) * 274877906944 = (-22928397771 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G024082TAtanRatio) = q11EdgeS005G024082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G024082TAtanH0 : Rat := ((1785366120157043386957864527760232235304187032046981908429627072091884897666406984628729496777727741912046859902750176091593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G024082TAtanH1 : Rat := ((491363365633777781375209221494829942459964803764091027020157371605307880158275779181491688475216671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G024082TAtanH2 : Rat := ((1218372600079911378635871807261008615670483183212642540430989009194332740893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G024082TAtanH3 : Rat := ((143910126618315133264089054764945109947523870090799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G024082TAtanH4 : Rat := ((13222481570653561598472911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082TAtanP1 : Rat := ((8411382789706591477225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082TAtanP2 : Rat := ((70751360434972241302268172476737007693700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082TAtanP3 : Rat := ((595116775511053372468078907166947995127592710057661239945655765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082TAtanP4 : Rat := ((5005755003399355457968139278406033135047246603952836786629072172758568914279307125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082TAtanP5 : Rat := ((42105321485080998815324805106397960395613587282572922612833742470273819452519997905773348044932355023916015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082TAtanP6 : Rat := ((354163976494673495013329368868433946864682717297846810951293326820707349895616111800137029549145106068507675621127045809804931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082TAtanH6_exact : hsum (-q11EdgeS005G024082TAtanDown ^ 2) 6 0 = q11EdgeS005G024082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G024082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G024082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G024082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G024082TAtanH5_exact : hsum (-q11EdgeS005G024082TAtanDown ^ 2) 5 1 = q11EdgeS005G024082TAtanH5 := by
  have hBridge1 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (-8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-8411382789706591477225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH6)) = q11EdgeS005G024082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G024082TAtanDown ^ 2) 5 0 q11EdgeS005G024082TAtanH6 q11EdgeS005G024082TAtanH5
    q11EdgeS005G024082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_49dfb56c3223c03b : q11EdgeS005G024082TAtanH4 = N3.frac (13222481570653561598472911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanH4_exact : hsum (-q11EdgeS005G024082TAtanDown ^ 2) 4 2 = q11EdgeS005G024082TAtanH4 := by
  have hBridge1 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (-8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-8411382789706591477225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8411382789706591477225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH5) = N3.frac (-8411382789706591477225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8411382789706591477225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13222481570653561598472911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH5)) = N3.frac (13222481570653561598472911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082TAtanH4 = N3.frac (13222481570653561598472911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49dfb56c3223c03b
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13222481570653561598472911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13222481570653561598472911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH5)) = q11EdgeS005G024082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G024082TAtanDown ^ 2) 4 1 q11EdgeS005G024082TAtanH5 q11EdgeS005G024082TAtanH4
    q11EdgeS005G024082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_59ae34affa3d9f2c : q11EdgeS005G024082TAtanH3 = N3.frac (143910126618315133264089054764945109947523870090799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanH3_exact : hsum (-q11EdgeS005G024082TAtanDown ^ 2) 3 3 = q11EdgeS005G024082TAtanH3 := by
  have hBridge1 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (-8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082TAtanH4 = N3.frac (13222481570653561598472911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49dfb56c3223c03b
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-8411382789706591477225 : Int) * (13222481570653561598472911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-111219353920607948296534810566701285487635951975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH4) = N3.frac (-111219353920607948296534810566701285487635951975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-111219353920607948296534810566701285487635951975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143910126618315133264089054764945109947523870090799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH4)) = N3.frac (143910126618315133264089054764945109947523870090799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082TAtanH3 = N3.frac (143910126618315133264089054764945109947523870090799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59ae34affa3d9f2c
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (143910126618315133264089054764945109947523870090799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143910126618315133264089054764945109947523870090799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH4)) = q11EdgeS005G024082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G024082TAtanDown ^ 2) 3 2 q11EdgeS005G024082TAtanH4 q11EdgeS005G024082TAtanH3
    q11EdgeS005G024082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_13b98a7e1e175d5d : q11EdgeS005G024082TAtanH2 = N3.frac (1218372600079911378635871807261008615670483183212642540430989009194332740893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanH2_exact : hsum (-q11EdgeS005G024082TAtanDown ^ 2) 2 4 = q11EdgeS005G024082TAtanH2 := by
  have hBridge1 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (-8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082TAtanH3 = N3.frac (143910126618315133264089054764945109947523870090799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59ae34affa3d9f2c
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-8411382789706591477225 : Int) * (143910126618315133264089054764945109947523870090799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1210483162301792353070672150766783159592631464432279509456817660290552775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH3) = N3.frac (-1210483162301792353070672150766783159592631464432279509456817660290552775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1210483162301792353070672150766783159592631464432279509456817660290552775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218372600079911378635871807261008615670483183212642540430989009194332740893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH3)) = N3.frac (1218372600079911378635871807261008615670483183212642540430989009194332740893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082TAtanH2 = N3.frac (1218372600079911378635871807261008615670483183212642540430989009194332740893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13b98a7e1e175d5d
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1218372600079911378635871807261008615670483183212642540430989009194332740893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218372600079911378635871807261008615670483183212642540430989009194332740893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH3)) = q11EdgeS005G024082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G024082TAtanDown ^ 2) 2 3 q11EdgeS005G024082TAtanH3 q11EdgeS005G024082TAtanH2
    q11EdgeS005G024082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_7023774ae7334d1f : q11EdgeS005G024082TAtanH1 = N3.frac (491363365633777781375209221494829942459964803764091027020157371605307880158275779181491688475216671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanH1_exact : hsum (-q11EdgeS005G024082TAtanDown ^ 2) 1 5 = q11EdgeS005G024082TAtanH1 := by
  have hBridge1 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (-8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082TAtanH2 = N3.frac (1218372600079911378635871807261008615670483183212642540430989009194332740893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13b98a7e1e175d5d
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-8411382789706591477225 : Int) * (1218372600079911378635871807261008615670483183212642540430989009194332740893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2049639663952447658040792630336596013259940900295762837609239801624876497052187873812553607132385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH2) = N3.frac (-2049639663952447658040792630336596013259940900295762837609239801624876497052187873812553607132385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2049639663952447658040792630336596013259940900295762837609239801624876497052187873812553607132385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491363365633777781375209221494829942459964803764091027020157371605307880158275779181491688475216671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH2)) = N3.frac (491363365633777781375209221494829942459964803764091027020157371605307880158275779181491688475216671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082TAtanH1 = N3.frac (491363365633777781375209221494829942459964803764091027020157371605307880158275779181491688475216671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7023774ae7334d1f
  have hInt23 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (491363365633777781375209221494829942459964803764091027020157371605307880158275779181491688475216671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491363365633777781375209221494829942459964803764091027020157371605307880158275779181491688475216671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH2)) = q11EdgeS005G024082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G024082TAtanDown ^ 2) 1 4 q11EdgeS005G024082TAtanH2 q11EdgeS005G024082TAtanH1
    q11EdgeS005G024082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_7fff3e6783c6778b : q11EdgeS005G024082TAtanH0 = N3.frac (1785366120157043386957864527760232235304187032046981908429627072091884897666406984628729496777727741912046859902750176091593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanH0_exact : hsum (-q11EdgeS005G024082TAtanDown ^ 2) 0 6 = q11EdgeS005G024082TAtanH0 := by
  have hBridge1 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (-8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082TAtanH1 = N3.frac (491363365633777781375209221494829942459964803764091027020157371605307880158275779181491688475216671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7023774ae7334d1f
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-8411382789706591477225 : Int) * (491363365633777781375209221494829942459964803764091027020157371605307880158275779181491688475216671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4133045357184265673687458437854993606299082383669985962019861990783904391263963249614733045407775273034038274363836817975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH1) = N3.frac (-4133045357184265673687458437854993606299082383669985962019861990783904391263963249614733045407775273034038274363836817975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4133045357184265673687458437854993606299082383669985962019861990783904391263963249614733045407775273034038274363836817975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785366120157043386957864527760232235304187032046981908429627072091884897666406984628729496777727741912046859902750176091593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH1)) = N3.frac (1785366120157043386957864527760232235304187032046981908429627072091884897666406984628729496777727741912046859902750176091593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082TAtanH0 = N3.frac (1785366120157043386957864527760232235304187032046981908429627072091884897666406984628729496777727741912046859902750176091593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fff3e6783c6778b
  have hInt23 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (1785366120157043386957864527760232235304187032046981908429627072091884897666406984628729496777727741912046859902750176091593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785366120157043386957864527760232235304187032046981908429627072091884897666406984628729496777727741912046859902750176091593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G024082TAtanDown ^ 2)) * q11EdgeS005G024082TAtanH1)) = q11EdgeS005G024082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G024082TAtanDown ^ 2) 0 5 q11EdgeS005G024082TAtanH1 q11EdgeS005G024082TAtanH0
    q11EdgeS005G024082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G024082TAtanP0_exact : (q11EdgeS005G024082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G024082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_78ef9b36ef055db9 : q11EdgeS005G024082TAtanP1 = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanP1_exact : (q11EdgeS005G024082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082TAtanP1 := by
  have hBridge1 : q11EdgeS005G024082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge9 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (8411382789706591477225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G024082TAtanP0 * (q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G024082TAtanP1 = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78ef9b36ef055db9
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8411382789706591477225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8411382789706591477225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082TAtanP0 * (q11EdgeS005G024082TAtanDown ^ 2)) = q11EdgeS005G024082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082TAtanDown ^ 2) 0 q11EdgeS005G024082TAtanP0 q11EdgeS005G024082TAtanP1 q11EdgeS005G024082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_a55cc75aa9f30eda : q11EdgeS005G024082TAtanP2 = N3.frac (70751360434972241302268172476737007693700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanP2_exact : (q11EdgeS005G024082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082TAtanP2 := by
  have hBridge1 : q11EdgeS005G024082TAtanP1 = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78ef9b36ef055db9
  have hBridge2 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge9 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (8411382789706591477225 : Int) * (8411382789706591477225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (70751360434972241302268172476737007693700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G024082TAtanP1 * (q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (70751360434972241302268172476737007693700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G024082TAtanP2 = N3.frac (70751360434972241302268172476737007693700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a55cc75aa9f30eda
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70751360434972241302268172476737007693700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (70751360434972241302268172476737007693700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082TAtanP1 * (q11EdgeS005G024082TAtanDown ^ 2)) = q11EdgeS005G024082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082TAtanDown ^ 2) 1 q11EdgeS005G024082TAtanP1 q11EdgeS005G024082TAtanP2 q11EdgeS005G024082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_544a4c498e06f876 : q11EdgeS005G024082TAtanP3 = N3.frac (595116775511053372468078907166947995127592710057661239945655765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanP3_exact : (q11EdgeS005G024082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082TAtanP3 := by
  have hBridge1 : q11EdgeS005G024082TAtanP2 = N3.frac (70751360434972241302268172476737007693700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a55cc75aa9f30eda
  have hBridge2 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge9 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (70751360434972241302268172476737007693700625 : Int) * (8411382789706591477225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (595116775511053372468078907166947995127592710057661239945655765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G024082TAtanP2 * (q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (595116775511053372468078907166947995127592710057661239945655765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G024082TAtanP3 = N3.frac (595116775511053372468078907166947995127592710057661239945655765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_544a4c498e06f876
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (595116775511053372468078907166947995127592710057661239945655765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (595116775511053372468078907166947995127592710057661239945655765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082TAtanP2 * (q11EdgeS005G024082TAtanDown ^ 2)) = q11EdgeS005G024082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082TAtanDown ^ 2) 2 q11EdgeS005G024082TAtanP2 q11EdgeS005G024082TAtanP3 q11EdgeS005G024082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f7e2b8850ad7bd5 : q11EdgeS005G024082TAtanP4 = N3.frac (5005755003399355457968139278406033135047246603952836786629072172758568914279307125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanP4_exact : (q11EdgeS005G024082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082TAtanP4 := by
  have hBridge1 : q11EdgeS005G024082TAtanP3 = N3.frac (595116775511053372468078907166947995127592710057661239945655765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_544a4c498e06f876
  have hBridge2 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge9 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (595116775511053372468078907166947995127592710057661239945655765625 : Int) * (8411382789706591477225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5005755003399355457968139278406033135047246603952836786629072172758568914279307125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G024082TAtanP3 * (q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (5005755003399355457968139278406033135047246603952836786629072172758568914279307125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G024082TAtanP4 = N3.frac (5005755003399355457968139278406033135047246603952836786629072172758568914279307125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f7e2b8850ad7bd5
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5005755003399355457968139278406033135047246603952836786629072172758568914279307125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5005755003399355457968139278406033135047246603952836786629072172758568914279307125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082TAtanP3 * (q11EdgeS005G024082TAtanDown ^ 2)) = q11EdgeS005G024082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082TAtanDown ^ 2) 3 q11EdgeS005G024082TAtanP3 q11EdgeS005G024082TAtanP4 q11EdgeS005G024082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_c6989aff2cb61082 : q11EdgeS005G024082TAtanP5 = N3.frac (42105321485080998815324805106397960395613587282572922612833742470273819452519997905773348044932355023916015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanP5_exact : (q11EdgeS005G024082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082TAtanP5 := by
  have hBridge1 : q11EdgeS005G024082TAtanP4 = N3.frac (5005755003399355457968139278406033135047246603952836786629072172758568914279307125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f7e2b8850ad7bd5
  have hBridge2 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge9 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (5005755003399355457968139278406033135047246603952836786629072172758568914279307125390625 : Int) * (8411382789706591477225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (42105321485080998815324805106397960395613587282572922612833742470273819452519997905773348044932355023916015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G024082TAtanP4 * (q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (42105321485080998815324805106397960395613587282572922612833742470273819452519997905773348044932355023916015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G024082TAtanP5 = N3.frac (42105321485080998815324805106397960395613587282572922612833742470273819452519997905773348044932355023916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c6989aff2cb61082
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42105321485080998815324805106397960395613587282572922612833742470273819452519997905773348044932355023916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (42105321485080998815324805106397960395613587282572922612833742470273819452519997905773348044932355023916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082TAtanP4 * (q11EdgeS005G024082TAtanDown ^ 2)) = q11EdgeS005G024082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082TAtanDown ^ 2) 4 q11EdgeS005G024082TAtanP4 q11EdgeS005G024082TAtanP5 q11EdgeS005G024082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_bbb275d95d4ebab9 : q11EdgeS005G024082TAtanP6 = N3.frac (354163976494673495013329368868433946864682717297846810951293326820707349895616111800137029549145106068507675621127045809804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanP6_exact : (q11EdgeS005G024082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082TAtanP6 := by
  have hBridge1 : q11EdgeS005G024082TAtanP5 = N3.frac (42105321485080998815324805106397960395613587282572922612833742470273819452519997905773348044932355023916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c6989aff2cb61082
  have hBridge2 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-91713591085 : Int) * (-91713591085 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8411382789706591477225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G024082TAtanDown ^ 2) = (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanDown) := pow_two q11EdgeS005G024082TAtanDown
  have hBridge9 : (q11EdgeS005G024082TAtanDown ^ 2) = N3.frac (8411382789706591477225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (42105321485080998815324805106397960395613587282572922612833742470273819452519997905773348044932355023916015625 : Int) * (8411382789706591477225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (354163976494673495013329368868433946864682717297846810951293326820707349895616111800137029549145106068507675621127045809804931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G024082TAtanP5 * (q11EdgeS005G024082TAtanDown ^ 2)) = N3.frac (354163976494673495013329368868433946864682717297846810951293326820707349895616111800137029549145106068507675621127045809804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G024082TAtanP6 = N3.frac (354163976494673495013329368868433946864682717297846810951293326820707349895616111800137029549145106068507675621127045809804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bbb275d95d4ebab9
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354163976494673495013329368868433946864682717297846810951293326820707349895616111800137029549145106068507675621127045809804931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (354163976494673495013329368868433946864682717297846810951293326820707349895616111800137029549145106068507675621127045809804931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082TAtanP5 * (q11EdgeS005G024082TAtanDown ^ 2)) = q11EdgeS005G024082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082TAtanDown ^ 2) 5 q11EdgeS005G024082TAtanP5 q11EdgeS005G024082TAtanP6 q11EdgeS005G024082TAtanP5_exact hBridge19
def q11EdgeS005G024082TAtanSeries : QI := ⟨((-2573380426657191424846222957765756409163364816148647672457241265907084319040943894094056408938299616966145493353334878334549435500177202115325698900203756331265 : Rat) / (9009 * 2 ^ 520)), ((-2573380426629022572589363647482508894697122083437446978731784886178295380304264217965868830619468458564312293102505353166044756815709110268543821679917962354431 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G024082TAtanShifted : QI := ⟨((5609395018201621280192645970344334356338081569101442246711241254061932063585558257714991720266842168856547926646383624883362575140905237263073669003439873900138984765657725963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1121879003643010647133479087194716198920297541014184059147607762286832180878246088796958844540547798937842032205057693376807546720603057623723942214310880282241059483500095281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G024082TAtanPositive : QI := ⟨((3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151 : Rat) / (859165191650390625 * 2 ^ 520)), ((17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082TAtanValue : QI := ⟨((1308824657339 : Rat) / 1099511627776), ((1308824657341 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6979bd35a0b01146 : q11EdgeS005G024082TAtanSeries.lo = N3.frac (-2573380426657191424846222957765756409163364816148647672457241265907084319040943894094056408938299616966145493353334878334549435500177202115325698900203756331265) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_f5ebd353435bb8b2 : q11EdgeS005G024082TAtanSeries.hi = N3.frac (-2573380426629022572589363647482508894697122083437446978731784886178295380304264217965868830619468458564312293102505353166044756815709110268543821679917962354431) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G024082TAtanSeries_exact : atser q11EdgeS005G024082TAtanRatio = q11EdgeS005G024082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G024082TAtanRatio q11EdgeS005G024082TAtanDown q11EdgeS005G024082TAtanUp q11EdgeS005G024082TAtanH0 q11EdgeS005G024082TAtanP6 q11EdgeS005G024082TAtanSeries
    q11EdgeS005G024082TAtanDown_exact q11EdgeS005G024082TAtanUp_exact q11EdgeS005G024082TAtanH0_exact q11EdgeS005G024082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G024082TAtanSeries.lo = N3.frac (-2573380426657191424846222957765756409163364816148647672457241265907084319040943894094056408938299616966145493353334878334549435500177202115325698900203756331265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6979bd35a0b01146
      have hBridge3 : q11EdgeS005G024082TAtanSeries.hi = N3.frac (-2573380426629022572589363647482508894697122083437446978731784886178295380304264217965868830619468458564312293102505353166044756815709110268543821679917962354431) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5ebd353435bb8b2
      have hBridge4 : q11EdgeS005G024082TAtanDown = N3.frac (-91713591085) (1099511627776) := by simp only [q11EdgeS005G024082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G024082TAtanUp = N3.frac (-22928397771) (274877906944) := by simp only [q11EdgeS005G024082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G024082TAtanH0 = N3.frac (1785366120157043386957864527760232235304187032046981908429627072091884897666406984628729496777727741912046859902750176091593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fff3e6783c6778b
      have hBridge7 : q11EdgeS005G024082TAtanP6 = N3.frac (354163976494673495013329368868433946864682717297846810951293326820707349895616111800137029549145106068507675621127045809804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bbb275d95d4ebab9
      have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-91713591085 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
      have hBridge11 : q11EdgeS005G024082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G024082TAtanDown) = N3.frac (91713591085) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-91713591085) (1099511627776))
      have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt15 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt16 : (-91713591085 : Int) * (1785366120157043386957864527760232235304187032046981908429627072091884897666406984628729496777727741912046859902750176091593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-163742338281096053174057009423828570153323710045516689258107731788880947051463920929427177610550347257181881744479112516976103908248405 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanH0) = N3.frac (-163742338281096053174057009423828570153323710045516689258107731788880947051463920929427177610550347257181881744479112516976103908248405) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (91713591085 : Int) * (354163976494673495013329368868433946864682717297846810951293326820707349895616111800137029549145106068507675621127045809804931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (32481650117270036602240276360820680167080128562521378570558216027923616998780553511775410775036856169296064958099869266234512184104659423828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G024082TAtanDown) * q11EdgeS005G024082TAtanP6) = N3.frac (32481650117270036602240276360820680167080128562521378570558216027923616998780553511775410775036856169296064958099869266234512184104659423828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (32481650117270036602240276360820680167080128562521378570558216027923616998780553511775410775036856169296064958099869266234512184104659423828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (32481650117270036602240276360820680167080128562521378570558216027923616998780553511775410775036856169296064958099869266234512184104659423828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G024082TAtanDown) * q11EdgeS005G024082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (32481650117270036602240276360820680167080128562521378570558216027923616998780553511775410775036856169296064958099869266234512184104659423828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt34 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt36 : ((-163742338281096053174057009423828570153323710045516689258107731788880947051463920929427177610550347257181881744479112516976103908248405 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (32481650117270036602240276360820680167080128562521378570558216027923616998780553511775410775036856169296064958099869266234512184104659423828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2573380426657191424846222957765756409163364816148647672457241265907084319040943894094056408938299616966145493353334878334549435500177202115325698900203756331265 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanH0) - (((-q11EdgeS005G024082TAtanDown) * q11EdgeS005G024082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-2573380426657191424846222957765756409163364816148647672457241265907084319040943894094056408938299616966145493353334878334549435500177202115325698900203756331265) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt39 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt41 : ((-163742338281096053174057009423828570153323710045516689258107731788880947051463920929427177610550347257181881744479112516976103908248405 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (32481650117270036602240276360820680167080128562521378570558216027923616998780553511775410775036856169296064958099869266234512184104659423828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2573380426657146405279160421495025704140328718685936099399053611276385525353529191960896099091132296246811292270684233988517509081374201081438529842242330550015 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanH0) + (((-q11EdgeS005G024082TAtanDown) * q11EdgeS005G024082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-2573380426657146405279160421495025704140328718685936099399053611276385525353529191960896099091132296246811292270684233988517509081374201081438529842242330550015) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-22928397771 : Int) * 1099511627776 - (-91713591085 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have hBridge47 : (q11EdgeS005G024082TAtanUp - q11EdgeS005G024082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt51 : ((-2573380426657146405279160421495025704140328718685936099399053611276385525353529191960896099091132296246811292270684233988517509081374201081438529842242330550015 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2573380426629022572589363647482508894697122083437446978731784886178295380304264217965868830619468458564312293102505353166044756815709110268543821679917962354431 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanH0) + (((-q11EdgeS005G024082TAtanDown) * q11EdgeS005G024082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G024082TAtanUp - q11EdgeS005G024082TAtanDown)) = N3.frac (-2573380426629022572589363647482508894697122083437446978731784886178295380304264217965868830619468458564312293102505353166044756815709110268543821679917962354431) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt55 : (-2573380426657191424846222957765756409163364816148647672457241265907084319040943894094056408938299616966145493353334878334549435500177202115325698900203756331265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2573380426657191424846222957765756409163364816148647672457241265907084319040943894094056408938299616966145493353334878334549435500177202115325698900203756331265 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanH0) - (((-q11EdgeS005G024082TAtanDown) * q11EdgeS005G024082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G024082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt59 : (-2573380426629022572589363647482508894697122083437446978731784886178295380304264217965868830619468458564312293102505353166044756815709110268543821679917962354431 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2573380426629022572589363647482508894697122083437446978731784886178295380304264217965868830619468458564312293102505353166044756815709110268543821679917962354431 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G024082TAtanDown * q11EdgeS005G024082TAtanH0) + (((-q11EdgeS005G024082TAtanDown) * q11EdgeS005G024082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G024082TAtanUp - q11EdgeS005G024082TAtanDown)) = q11EdgeS005G024082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_19fc6a686cb8377e : q11EdgeS005G024082TAtanShifted.lo = N3.frac (5609395018201621280192645970344334356338081569101442246711241254061932063585558257714991720266842168856547926646383624883362575140905237263073669003439873900138984765657725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_c467ef013eba2efe : q11EdgeS005G024082TAtanShifted.hi = N3.frac (1121879003643010647133479087194716198920297541014184059147607762286832180878246088796958844540547798937842032205057693376807546720603057623723942214310880282241059483500095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G024082TAtanShifted_exact : atanS q11EdgeS005G024082TAtanReduced = q11EdgeS005G024082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G024082TAtanReduced q11EdgeS005G024082TAtanRatio q11EdgeS005G024082TAtanIndex q11EdgeS005G024082TAtanSeries q11EdgeS005G024082TAtanShifted
    q11EdgeS005G024082TAtanIndex_exact q11EdgeS005G024082TAtanRatio_exact q11EdgeS005G024082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G024082TAtanShifted.lo = N3.frac (5609395018201621280192645970344334356338081569101442246711241254061932063585558257714991720266842168856547926646383624883362575140905237263073669003439873900138984765657725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19fc6a686cb8377e
      have hBridge3 : q11EdgeS005G024082TAtanShifted.hi = N3.frac (1121879003643010647133479087194716198920297541014184059147607762286832180878246088796958844540547798937842032205057693376807546720603057623723942214310880282241059483500095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c467ef013eba2efe
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (463647609000806116214 : Rat) = N3.frac (463647609000806116214) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (463647609000806116214 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (463647609000806116214 : Int) * 1 * (500000000000000000000 : Int) = (231823804500403058107 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((463647609000806116214 : Rat) / ((10 : Rat)^21)) = N3.frac (231823804500403058107) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (463647609000806116215 : Rat) = N3.frac (463647609000806116215) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (463647609000806116215 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (463647609000806116215 : Int) * 1 * (200000000000000000000 : Int) = (92729521800161223243 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((463647609000806116215 : Rat) / ((10 : Rat)^21)) = N3.frac (92729521800161223243) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G024082TAtanSeries.lo = N3.frac (-2573380426657191424846222957765756409163364816148647672457241265907084319040943894094056408938299616966145493353334878334549435500177202115325698900203756331265) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6979bd35a0b01146
      have hBridge23 : q11EdgeS005G024082TAtanSeries.hi = N3.frac (-2573380426629022572589363647482508894697122083437446978731784886178295380304264217965868830619468458564312293102505353166044756815709110268543821679917962354431) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5ebd353435bb8b2
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((231823804500403058107 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2573380426657191424846222957765756409163364816148647672457241265907084319040943894094056408938299616966145493353334878334549435500177202115325698900203756331265 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5609395018201621280192645970344334356338081569101442246711241254061932063585558257714991720266842168856547926646383624883362575140905237263073669003439873900138984765657725963 : Int) * 500000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G024082TAtanSeries.lo) = N3.frac (5609395018201621280192645970344334356338081569101442246711241254061932063585558257714991720266842168856547926646383624883362575140905237263073669003439873900138984765657725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
      have hInt32 : ((92729521800161223243 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2573380426629022572589363647482508894697122083437446978731784886178295380304264217965868830619468458564312293102505353166044756815709110268543821679917962354431 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1121879003643010647133479087194716198920297541014184059147607762286832180878246088796958844540547798937842032205057693376807546720603057623723942214310880282241059483500095281 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G024082TAtanSeries.hi) = N3.frac (1121879003643010647133479087194716198920297541014184059147607762286832180878246088796958844540547798937842032205057693376807546720603057623723942214310880282241059483500095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (5609395018201621280192645970344334356338081569101442246711241254061932063585558257714991720266842168856547926646383624883362575140905237263073669003439873900138984765657725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5609395018201621280192645970344334356338081569101442246711241254061932063585558257714991720266842168856547926646383624883362575140905237263073669003439873900138984765657725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G024082TAtanSeries.lo) = q11EdgeS005G024082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
      have hInt39 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
      have hInt40 : (1121879003643010647133479087194716198920297541014184059147607762286832180878246088796958844540547798937842032205057693376807546720603057623723942214310880282241059483500095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1121879003643010647133479087194716198920297541014184059147607762286832180878246088796958844540547798937842032205057693376807546720603057623723942214310880282241059483500095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G024082TAtanSeries.hi) = q11EdgeS005G024082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G024082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_bce89b675841e18a : q11EdgeS005G024082TAtanPositive.lo = N3.frac (3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5e31486a1eccf40 : q11EdgeS005G024082TAtanPositive.hi = N3.frac (17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082TAtanPositive_exact : atanP q11EdgeS005G024082TAtanMagnitude = q11EdgeS005G024082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082TAtanMagnitude q11EdgeS005G024082TAtanReduced q11EdgeS005G024082TAtanShifted q11EdgeS005G024082TAtanPositive q11EdgeS005G024082TAtanReduced_exact q11EdgeS005G024082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G024082TAtanMagnitude = N3.frac (2500573891) (1000000000) := by simp only [q11EdgeS005G024082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082TAtanShifted.lo = N3.frac (5609395018201621280192645970344334356338081569101442246711241254061932063585558257714991720266842168856547926646383624883362575140905237263073669003439873900138984765657725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19fc6a686cb8377e
  have hBridge3 : q11EdgeS005G024082TAtanShifted.hi = N3.frac (1121879003643010647133479087194716198920297541014184059147607762286832180878246088796958844540547798937842032205057693376807546720603057623723942214310880282241059483500095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c467ef013eba2efe
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (2500573891 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G024082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1121879003643010647133479087194716198920297541014184059147607762286832180878246088796958844540547798937842032205057693376807546720603057623723942214310880282241059483500095281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082TAtanShifted.hi) = N3.frac (3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5609395018201621280192645970344334356338081569101442246711241254061932063585558257714991720266842168856547926646383624883362575140905237263073669003439873900138984765657725963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082TAtanShifted.lo) = N3.frac (17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G024082TAtanPositive.lo = N3.frac (3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bce89b675841e18a
  have hBridge46 : q11EdgeS005G024082TAtanPositive.hi = N3.frac (17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5e31486a1eccf40
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082TAtanShifted.hi) = q11EdgeS005G024082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082TAtanShifted.lo) = q11EdgeS005G024082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G024082TAtanValue_exact : atanI q11LiteralS005G024082T = q11EdgeS005G024082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G024082T q11EdgeS005G024082TAtanMagnitude q11EdgeS005G024082TAtanPositive q11EdgeS005G024082TAtanValue q11EdgeS005G024082TAtanMagnitude_exact q11EdgeS005G024082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G024082T = N3.frac (2500573891) (1000000000) := by simp only [q11LiteralS005G024082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082TAtanPositive.lo = N3.frac (3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bce89b675841e18a
  have hBridge3 : q11EdgeS005G024082TAtanPositive.hi = N3.frac (17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5e31486a1eccf40
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (2500573891 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G024082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt10 : (1308824657339 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 212159002877699192502355417475817525022802065818717261117221850114129628628351263100235389584129261686004538142531564343812958250475920499964465235589804474081172486331826176 rfl
  have hInt11 : (3510395592049088738861114638378363492465589021772201252429948703047691249958694241724762344999429671359493332994512925505238296371343361457696812181412108546455924462929107151 : Int) * 1099511627776 < ((1308824657339 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2736838595775935018192527180396166551209170753461479807728275343403677308552620043394102636592277793491229275587987303628390868171712230101779205269679033925918827513668173823 rfl
  have hBridge12 : (rdn q11EdgeS005G024082TAtanPositive.lo) = N3.frac (1308824657339) 1099511627776 := root129_rdn_cert (1308824657339 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((1308824657341 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1084398330438293478915811873072976489427360904361718589682639069609224183916216278899479330109106024314650270557774421334187983302975538905777876333815534205000089241839992831 rfl
  have hInt15 : (17551977960258875649854047597487404955858723309777283913082340393092690017320280824731559400862569465292487350005879645906297485662089829843335198635729774008389526729120007157 : Int) * 1099511627776 ≤ (1308824657341 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13660589662829877574558601116286943891732503192039266754544846897979810501988640253572210800772929251571518798094819918526831148807965214102940476192528657794999910758160007168 rfl
  have hBridge16 : (rup q11EdgeS005G024082TAtanPositive.hi) = N3.frac (1308824657341) 1099511627776 := root129_rup_cert (1308824657341 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G024082TAtanValue.lo = N3.frac (1308824657339) (1099511627776) := by simp only [q11EdgeS005G024082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G024082TAtanValue.hi = N3.frac (1308824657341) (1099511627776) := by simp only [q11EdgeS005G024082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1308824657339 : Int) * 1099511627776 = (1308824657339 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G024082TAtanPositive.lo) = q11EdgeS005G024082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1308824657341 : Int) * 1099511627776 = (1308824657341 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G024082TAtanPositive.hi) = q11EdgeS005G024082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G024082T : QI := ⟨((1308824657339 : Rat) / 549755813888), ((1308824657341 : Rat) / 549755813888)⟩
theorem q11EdgeS005G024082T_exact : smul 2 (atanI q11LiteralS005G024082T) = q11EdgeS005G024082T := by
  exact q11TFromAtan082_exact q11LiteralS005G024082T q11EdgeS005G024082TAtanValue q11EdgeS005G024082T q11EdgeS005G024082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G024082TAtanValue.lo = N3.frac (1308824657339) (1099511627776) := by simp only [q11EdgeS005G024082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G024082TAtanValue.hi = N3.frac (1308824657341) (1099511627776) := by simp only [q11EdgeS005G024082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G024082T.lo = N3.frac (1308824657339) (549755813888) := by simp only [q11EdgeS005G024082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G024082T.hi = N3.frac (1308824657341) (549755813888) := by simp only [q11EdgeS005G024082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1308824657339 : Int) * (549755813888 : Int) = (1308824657339 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G024082TAtanValue.lo) = N3.frac (1308824657339) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1308824657339 : Int) * 549755813888 = (1308824657339 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G024082TAtanValue.lo) = q11EdgeS005G024082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1308824657341 : Int) * (549755813888 : Int) = (1308824657341 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G024082TAtanValue.hi) = N3.frac (1308824657341) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1308824657341 : Int) * 549755813888 = (1308824657341 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G024082TAtanValue.hi) = q11EdgeS005G024082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
