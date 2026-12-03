/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G014.Edges08_08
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

def q11EdgeS005G014082PE : List EV := [q11EdgeS005G014082P00, q11EdgeS005G014082P01, q11EdgeS005G014082P02, q11EdgeS005G014082P03, q11EdgeS005G014082P04, q11EdgeS005G014082P05, q11EdgeS005G014082P06, q11EdgeS005G014082P07, q11EdgeS005G014082P08]
def q11EdgeS005G014082FE : List EV := [q11EdgeS005G014082F00, q11EdgeS005G014082F01, q11EdgeS005G014082F02, q11EdgeS005G014082F03, q11EdgeS005G014082F04]
theorem q11EdgeS005G014082PE_exact : q11PEdges q11EdgeS005G014082X q11EdgeS005G014082Y = q11EdgeS005G014082PE := by
  change [edge (q11EdgeS005G014082X - pinnedEdge 0) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X - pinnedEdge 1) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X - pinnedEdge 2) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X - pinnedEdge 3) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X - pinnedEdge 4) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X - pinnedEdge 5) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X - pinnedEdge 6) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X - pinnedEdge 7) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X - pinnedEdge 8) q11EdgeS005G014082Y] = q11EdgeS005G014082PE
  rw [q11EdgeS005G014082P00_exact, q11EdgeS005G014082P01_exact, q11EdgeS005G014082P02_exact, q11EdgeS005G014082P03_exact, q11EdgeS005G014082P04_exact, q11EdgeS005G014082P05_exact, q11EdgeS005G014082P06_exact, q11EdgeS005G014082P07_exact, q11EdgeS005G014082P08_exact]
  rfl
theorem q11EdgeS005G014082FE_exact : q11FEdges q11EdgeS005G014082X q11EdgeS005G014082Y = q11EdgeS005G014082FE := by
  change [edge (q11EdgeS005G014082X + frequencyEdge 0) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X + frequencyEdge 1) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X + frequencyEdge 2) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X + frequencyEdge 3) q11EdgeS005G014082Y, edge (q11EdgeS005G014082X + frequencyEdge 4) q11EdgeS005G014082Y] = q11EdgeS005G014082FE
  rw [q11EdgeS005G014082F00_exact, q11EdgeS005G014082F01_exact, q11EdgeS005G014082F02_exact, q11EdgeS005G014082F03_exact, q11EdgeS005G014082F04_exact]
  rfl
def q11EdgeS005G014082W : QI := ⟨((-342616758202394410663846279408220210932867671350963 : Rat) / 91669657830906713258065920000000000000000000000000), ((-20153926914893363951787432604604433737863033081891 : Rat) / 5392332813582747838709760000000000000000000000000)⟩
def q11EdgeS005G014082D : QI := ⟨((382176310405318964275406552595415549828523521 : Rat) / 125159639491797965835012669440000000000000000), ((382176312158330448137427915813665441545862209 : Rat) / 125159639491797965835012669440000000000000000)⟩
theorem q11EdgeS005G014082WCore_exact : q11WIcore q11EdgeS005G014082X q11EdgeS005G014082PE q11EdgeS005G014082FE q11EdgeS005G014082E0 q11EdgeS005G014082E2 q11LiteralS005G014082FS48 = q11EdgeS005G014082W := by
  exact q11WICore082_exact q11EdgeS005G014082X q11EdgeS005G014082PE q11EdgeS005G014082FE q11EdgeS005G014082E0 q11EdgeS005G014082E2 q11LiteralS005G014082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G014082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G014082X = (Li2Lean.P0.Q11Data.N3.frac (165539233490322559249) (227664057987200005000)) := by unfold q11EdgeS005G014082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G014082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (29905114807) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (59810229753) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G014082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9734467419) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (38937869683) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G014082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11336698845) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (11336698847) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G014082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2388287531) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (9553150127) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G014082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2105275621) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1052637809) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G014082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1761739193) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-14093913541) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G014082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-28179574561) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-28179574557) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G014082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-45975077293) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-2873442291) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G014082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4302845607) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-68845529665) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G014082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (328832052745) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (328832054541) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G014082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1108547126249) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1082565553) (1073741824))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G014082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (286107281097) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (2288858249101) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G014082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1888870552807) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (3777741105621) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G014082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5512212557061) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2756106278535) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G014082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (59904039637) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (59904039639) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G014082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-354229665765) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-88557416327) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G014082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-226161112119) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-56540278009) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G014082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0035 : ((29905114807 : Int) * (1099511627776) - (-68845529665) * (549755813888)) * (1099511627776) = (128655759279) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (29905114807) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-68845529665) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (128655759279) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((59810229753 : Int) * (68719476736) - (-4302845607) * (1099511627776)) * (1099511627776) = (128655759465) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (59810229753) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-4302845607) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (128655759465) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (128655759279) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (128655759465) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((59904039637 : Int) * (274877906944) - (-88557416327) * (549755813888)) * (549755813888) = (237018872291) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (59904039637) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-88557416327) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (237018872291) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((59904039639 : Int) * (1099511627776) - (-354229665765) * (549755813888)) * (1099511627776) = (474037745043) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (59904039639) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-354229665765) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (474037745043) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082E0.g q11EdgeS005G014082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (237018872291) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (474037745043) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((128655759279 : Int) * (549755813888) + (237018872291) * (1099511627776)) * (1099511627776) = (602693503861) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (128655759279) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (237018872291) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (602693503861) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((128655759465 : Int) * (1099511627776) + (474037745043) * (1099511627776)) * (274877906944) = (150673376127) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (128655759465) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (474037745043) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (150673376127) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082E0.g q11EdgeS005G014082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (602693503861) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (150673376127) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (7021266684352536248320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((165539233490322559249 : Int) * (1257187716482548928405104471)) * (7021266684352536248320000000000000000000000000) = (12241993584704123887957795190392002297407782487) * (227664057987200005000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (165539233490322559249) (227664057987200005000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12241993584704123887957795190392002297407782487) (7021266684352536248320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (14920191704249139527680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((165539233490322559249 : Int) * (157148464642155793327314923)) * (14920191704249139527680000000000000000000000000) = (26014236381043526859303045859695029182749372827) * (227664057987200005000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (165539233490322559249) (227664057987200005000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (26014236381043526859303045859695029182749372827) (14920191704249139527680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (227664057987200005000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (227664057987200005000) ≤ (165539233490322559249) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (165539233490322559249) (227664057987200005000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G014082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12241993584704123887957795190392002297407782487) (7021266684352536248320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (26014236381043526859303045859695029182749372827) (14920191704249139527680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0110 : ((328832052745 : Int) * (549755813888) - (59904039639) * (1099511627776)) * (1099511627776) = (209023973467) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (328832052745) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (59904039639) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (209023973467) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((328832054541 : Int) * (549755813888) - (59904039637) * (1099511627776)) * (1099511627776) = (209023975267) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (328832054541) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (59904039637) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (209023975267) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F00.g q11EdgeS005G014082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (209023973467) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (209023975267) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (7021266684352536248320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (7021266684352536248320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((12241993584704123887957795190392002297407782487 : Int) * (1099511627776) + (209023973467) * (7021266684352536248320000000000000000000000000)) * (7021266684352536248320000000000000000000000000) = (13576779888059005490714695622501835061079657487) * (7021266684352536248320000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (12241993584704123887957795190392002297407782487) (7021266684352536248320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (209023973467) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (13576779888059005490714695622501835061079657487) (7021266684352536248320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (14920191704249139527680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (7460095852124569763840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((26014236381043526859303045859695029182749372827 : Int) * (1099511627776) + (209023975267) * (14920191704249139527680000000000000000000000000)) * (7460095852124569763840000000000000000000000000) = (14425328650049176906586619799763238392033866101) * (14920191704249139527680000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (26014236381043526859303045859695029182749372827) (14920191704249139527680000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (209023975267) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14425328650049176906586619799763238392033866101) (7460095852124569763840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G014082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F00.g q11EdgeS005G014082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13576779888059005490714695622501835061079657487) (7021266684352536248320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14425328650049176906586619799763238392033866101) (7460095852124569763840000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (7021266684352536248320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (7021266684352536248320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((13576779888059005490714695622501835061079657487 : Int) * (2000000000000000000000) + (1693147180559945309417) * (7021266684352536248320000000000000000000000000)) * (7021266684352536248320000000000000000000000000) = (19520798833344491601094616782238960434294377487) * (7021266684352536248320000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (13576779888059005490714695622501835061079657487) (7021266684352536248320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19520798833344491601094616782238960434294377487) (7021266684352536248320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (7460095852124569763840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (7460095852124569763840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((14425328650049176906586619799763238392033866101 : Int) * (1000000000000000000000) + (846573590279972654709) * (7460095852124569763840000000000000000000000000)) * (7460095852124569763840000000000000000000000000) = (20740848779415005898869016079909996385956426101) * (7460095852124569763840000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (14425328650049176906586619799763238392033866101) (7460095852124569763840000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20740848779415005898869016079909996385956426101) (7460095852124569763840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G014082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F00.g q11EdgeS005G014082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19520798833344491601094616782238960434294377487) (7021266684352536248320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20740848779415005898869016079909996385956426101) (7460095852124569763840000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0169 : ((29905114807 : Int) * (1099511627776) - (38937869683) * (549755813888)) * (1099511627776) = (20872359931) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (29905114807) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (38937869683) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20872359931) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((59810229753 : Int) * (274877906944) - (9734467419) * (1099511627776)) * (1099511627776) = (20872360077) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (59810229753) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (9734467419) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (20872360077) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20872359931) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (20872360077) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (20872359931)) * (103079215104000000000000) = (146106519517) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (20872359931) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (146106519517) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (20872360077)) * (34359738368000000000000) = (48702173513) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (20872360077) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (48702173513) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (146106519517) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (48702173513) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((9734467419 : Int) * (549755813888) - (11336698847) * (274877906944)) * (549755813888) = (8132235991) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (9734467419) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (11336698847) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (8132235991) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((38937869683 : Int) * (549755813888) - (11336698845) * (1099511627776)) * (1099511627776) = (16264471993) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (38937869683) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (11336698845) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (16264471993) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8132235991) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (16264471993) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (8132235991)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (8132235991) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (16264471993)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (16264471993) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0273 : ((11336698845 : Int) * (1099511627776) - (9553150127) * (549755813888)) * (1099511627776) = (13120247563) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (11336698845) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (9553150127) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (13120247563) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((11336698847 : Int) * (274877906944) - (2388287531) * (549755813888)) * (549755813888) = (6560123785) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (11336698847) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2388287531) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (6560123785) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13120247563) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6560123785) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (13120247563)) * (16492674416640000000000) = (56523420567068311439) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (13120247563) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (56523420567068311439) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (6560123785)) * (1649267441664000000000) = (5652342059722505521) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (6560123785) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5652342059722505521) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (56523420567068311439) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (5652342059722505521) (1649267441664000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((2388287531 : Int) * (549755813888) - (-1052637809) * (274877906944)) * (549755813888) = (5829212871) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (2388287531) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-1052637809) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5829212871) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((9553150127 : Int) * (1099511627776) - (-2105275621) * (1099511627776)) * (274877906944) = (2914606437) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (9553150127) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-2105275621) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2914606437) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5829212871) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2914606437) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (5829212871)) * (68719476736000000000000) = (402097422170015774253) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (5829212871) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (402097422170015774253) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (2914606437)) * (34359738368000000000000) = (201048711188477454391) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (2914606437) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (201048711188477454391) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (402097422170015774253) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (201048711188477454391) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0376 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((-2105275621 : Int) * (1099511627776) - (-14093913541) * (1099511627776)) * (34359738368) = (374644935) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (-2105275621) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-14093913541) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (374644935) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((-1052637809 : Int) * (137438953472) - (-1761739193) * (549755813888)) * (549755813888) = (5994318963) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (-1052637809) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-1761739193) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (5994318963) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (374644935) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (5994318963) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (17179869184000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (374644935)) * (17179869184000000000) = (130303602333494373) * (7500000000) * (34359738368) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (374644935) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (130303602333494373) (17179869184000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (5994318963)) * (1374389534720000000000) = (10424288191896633677) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (5994318963) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10424288191896633677) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (130303602333494373) (17179869184000000000)), (Li2Lean.P0.Q11Data.N3.frac (10424288191896633677) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((-1761739193 : Int) * (1099511627776) - (-28179574557) * (137438953472)) * (1099511627776) = (14085661013) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (-1761739193) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-28179574557) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14085661013) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((-14093913541 : Int) * (1099511627776) - (-28179574561) * (1099511627776)) * (274877906944) = (3521415255) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (-14093913541) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-28179574561) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3521415255) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14085661013) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3521415255) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (14085661013)) * (103079215104000000000000) = (1132694226227238110903) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (14085661013) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1132694226227238110903) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (3521415255)) * (1717986918400000000000) = (18878237113169017027) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (3521415255) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (18878237113169017027) (1717986918400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1132694226227238110903) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (18878237113169017027) (1717986918400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((-28179574561 : Int) * (68719476736) - (-2873442291) * (1099511627776)) * (1099511627776) = (17795502095) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-28179574561) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-2873442291) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (17795502095) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-28179574557 : Int) * (1099511627776) - (-45975077293) * (1099511627776)) * (68719476736) = (1112218921) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-28179574557) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-45975077293) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1112218921) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17795502095) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1112218921) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (17795502095)) * (20615843020800000000000) = (333665664277690899581) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (17795502095) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (333665664277690899581) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (1112218921)) * (6442450944000000000000) = (104270523842637781079) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1112218921) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (104270523842637781079) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (333665664277690899581) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (104270523842637781079) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-45975077293 : Int) * (1099511627776) - (-68845529665) * (1099511627776)) * (274877906944) = (5717613093) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-45975077293) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-68845529665) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5717613093) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-2873442291 : Int) * (68719476736) - (-4302845607) * (68719476736)) * (17179869184) = (357350829) * (68719476736) * (68719476736) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-2873442291) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-4302845607) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (357350829) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P07.g q11EdgeS005G014082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5717613093) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (357350829) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (5717613093)) * (8589934592000000000000) = (178675409154344128969) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5717613093) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (178675409154344128969) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (536870912000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (357350829)) * (536870912000000000000) = (11167213406130883057) * (93750000000) * (17179869184) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (357350829) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (11167213406130883057) (536870912000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P07.g q11EdgeS005G014082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (178675409154344128969) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (11167213406130883057) (536870912000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0576 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((1108547126249 : Int) * (1099511627776) - (328832054541) * (1099511627776)) * (274877906944) = (194928767927) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1108547126249) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (328832054541) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (194928767927) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1073741824 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((1082565553 : Int) * (1099511627776) - (328832052745) * (1073741824)) * (1099511627776) = (779715073527) * (1073741824) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (1082565553) (1073741824)) - (Li2Lean.P0.Q11Data.N3.frac (328832052745) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (779715073527) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (194928767927) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (779715073527) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (194928767927)) * (51539607552000000000000) = (28441889043676808210257) * (187500000000) * (274877906944) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (194928767927) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (28441889043676808210257) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (779715073527)) * (68719476736000000000000) = (37922518813371986646619) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (779715073527) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (37922518813371986646619) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28441889043676808210257) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (37922518813371986646619) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (1073741824 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((286107281097 : Int) * (1073741824) - (1082565553) * (137438953472)) * (137438953472) = (147538890313) * (137438953472) * (1073741824) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (286107281097) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (1082565553) (1073741824)) = (Li2Lean.P0.Q11Data.N3.frac (147538890313) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((2288858249101 : Int) * (1099511627776) - (1108547126249) * (1099511627776)) * (274877906944) = (295077780713) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (2288858249101) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1108547126249) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (295077780713) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F02.g q11EdgeS005G014082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (147538890313) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (295077780713) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (147538890313)) * (41231686041600000000000) = (9620696422577787642853) * (300000000000) * (137438953472) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (147538890313) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (9620696422577787642853) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (295077780713)) * (82463372083200000000000) = (19241392850828659765253) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (295077780713) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (19241392850828659765253) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F02.g q11EdgeS005G014082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9620696422577787642853) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (19241392850828659765253) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((1888870552807 : Int) * (1099511627776) - (2288858249101) * (549755813888)) * (1099511627776) = (1488882856513) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1888870552807) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2288858249101) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1488882856513) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((3777741105621 : Int) * (137438953472) - (286107281097) * (1099511627776)) * (1099511627776) = (1488882856845) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (3777741105621) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (286107281097) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1488882856845) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F03.g q11EdgeS005G014082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1488882856513) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1488882856845) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1488882856513)) * (549755813888000000000000) = (3318985785267938800157) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1488882856513) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3318985785267938800157) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1488882856845)) * (109951162777600000000000) = (663797157201605218341) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1488882856845) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (663797157201605218341) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F03.g q11EdgeS005G014082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3318985785267938800157) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (663797157201605218341) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0709 : ((5512212557061 : Int) * (1099511627776) - (3777741105621) * (1099511627776)) * (68719476736) = (108404465715) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (5512212557061) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3777741105621) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (108404465715) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((2756106278535 : Int) * (549755813888) - (1888870552807) * (549755813888)) * (17179869184) = (27101116429) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (2756106278535) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1888870552807) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (27101116429) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F04.g q11EdgeS005G014082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (108404465715) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (27101116429) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (108404465715)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (108404465715) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (27101116429)) * (1) = (0) * (1) * (17179869184) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (27101116429) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F04.g q11EdgeS005G014082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (7460095852124569763840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (14920191704249139527680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((602693503861 : Int) * (7460095852124569763840000000000000000000000000) - (20740848779415005898869016079909996385956426101) * (1099511627776)) * (14920191704249139527680000000000000000000000000) = (-33303245972373745507666621068432720890809336577) * (1099511627776) * (7460095852124569763840000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (602693503861) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (20740848779415005898869016079909996385956426101) (7460095852124569763840000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-33303245972373745507666621068432720890809336577) (14920191704249139527680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (7021266684352536248320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (7021266684352536248320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((150673376127 : Int) * (7021266684352536248320000000000000000000000000) - (19520798833344491601094616782238960434294377487) * (274877906944)) * (7021266684352536248320000000000000000000000000) = (-15672115729704044668364639832547187973356877487) * (274877906944) * (7021266684352536248320000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (150673376127) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (19520798833344491601094616782238960434294377487) (7021266684352536248320000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-15672115729704044668364639832547187973356877487) (7021266684352536248320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082E0.g q11EdgeS005G014082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G014082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F00.g q11EdgeS005G014082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-33303245972373745507666621068432720890809336577) (14920191704249139527680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-15672115729704044668364639832547187973356877487) (7021266684352536248320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (146106519517) * (1)) * (103079215104000000000000) = (146106519517) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (146106519517) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (146106519517) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (34359738368000000000000) + (48702173513) * (1)) * (34359738368000000000000) = (48702173513) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (48702173513) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (48702173513) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (146106519517) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (48702173513) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((146106519517 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (146106519517) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (146106519517) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (146106519517) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((48702173513 : Int) * (1) + (0) * (34359738368000000000000)) * (34359738368000000000000) = (48702173513) * (34359738368000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (48702173513) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (48702173513) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (146106519517) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (48702173513) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((146106519517 : Int) * (16492674416640000000000) + (56523420567068311439) * (103079215104000000000000)) * (137438953472000000000000) = (471028504920377954681) * (103079215104000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (146106519517) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (56523420567068311439) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (471028504920377954681) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((48702173513 : Int) * (1649267441664000000000) + (5652342059722505521) * (34359738368000000000000)) * (206158430208000000000000) = (706542757757526231203) * (34359738368000000000000) * (1649267441664000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (48702173513) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (5652342059722505521) (1649267441664000000000)) = (Li2Lean.P0.Q11Data.N3.frac (706542757757526231203) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (471028504920377954681) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (706542757757526231203) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((471028504920377954681 : Int) * (68719476736000000000000) + (402097422170015774253) * (137438953472000000000000)) * (137438953472000000000000) = (1275223349260409503187) * (137438953472000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (471028504920377954681) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (402097422170015774253) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1275223349260409503187) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((706542757757526231203 : Int) * (34359738368000000000000) + (201048711188477454391) * (206158430208000000000000)) * (206158430208000000000000) = (1912835024888390957549) * (206158430208000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (706542757757526231203) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (201048711188477454391) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1912835024888390957549) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1275223349260409503187) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1912835024888390957549) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (17179869184000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((1275223349260409503187 : Int) * (17179869184000000000) + (130303602333494373) * (137438953472000000000000)) * (137438953472000000000000) = (2317652167928364487187) * (137438953472000000000000) * (17179869184000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (1275223349260409503187) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (130303602333494373) (17179869184000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2317652167928364487187) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((1912835024888390957549 : Int) * (1374389534720000000000) + (10424288191896633677) * (206158430208000000000000)) * (206158430208000000000000) = (3476478253672886009099) * (206158430208000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (1912835024888390957549) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (10424288191896633677) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3476478253672886009099) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2317652167928364487187) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3476478253672886009099) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((2317652167928364487187 : Int) * (103079215104000000000000) + (1132694226227238110903) * (137438953472000000000000)) * (412316860416000000000000) = (11483733408694045905173) * (137438953472000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (2317652167928364487187) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1132694226227238110903) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11483733408694045905173) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((3476478253672886009099 : Int) * (1717986918400000000000) + (18878237113169017027) * (206158430208000000000000)) * (206158430208000000000000) = (5741866707253168052339) * (206158430208000000000000) * (1717986918400000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (3476478253672886009099) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (18878237113169017027) (1717986918400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5741866707253168052339) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11483733408694045905173) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5741866707253168052339) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((11483733408694045905173 : Int) * (20615843020800000000000) + (333665664277690899581) * (412316860416000000000000)) * (137438953472000000000000) = (6052348898082621298931) * (412316860416000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (11483733408694045905173) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (333665664277690899581) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6052348898082621298931) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((5741866707253168052339 : Int) * (6442450944000000000000) + (104270523842637781079) * (206158430208000000000000)) * (68719476736000000000000) = (3026174490072525682289) * (206158430208000000000000) * (6442450944000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (5741866707253168052339) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (104270523842637781079) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3026174490072525682289) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6052348898082621298931) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3026174490072525682289) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((6052348898082621298931 : Int) * (8589934592000000000000) + (178675409154344128969) * (137438953472000000000000)) * (27487790694400000000000) = (1782231088910425472487) * (137438953472000000000000) * (8589934592000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (6052348898082621298931) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (178675409154344128969) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1782231088910425472487) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (536870912000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((3026174490072525682289 : Int) * (536870912000000000000) + (11167213406130883057) * (68719476736000000000000)) * (13743895347200000000000) = (891115561211455742717) * (68719476736000000000000) * (536870912000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (3026174490072525682289) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (11167213406130883057) (536870912000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (891115561211455742717) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P07.g q11EdgeS005G014082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1782231088910425472487) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (891115561211455742717) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (1782231088910425472487)) * (13743895347200000000000) = (1782231088910425472487) * (1) * (27487790694400000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1782231088910425472487) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1782231088910425472487) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (891115561211455742717)) * (6871947673600000000000) = (891115561211455742717) * (1) * (13743895347200000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (891115561211455742717) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (891115561211455742717) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P07.g q11EdgeS005G014082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1782231088910425472487) (13743895347200000000000)), (Li2Lean.P0.Q11Data.N3.frac (891115561211455742717) (6871947673600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (14920191704249139527680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (1909784538143889859543040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-33303245972373745507666621068432720890809336577 : Int) * (6871947673600000000000) - (891115561211455742717) * (14920191704249139527680000000000000000000000000)) * (1909784538143889859543040000000000000000000000000) = (-4510465612394675772328040556008046859942784534981) * (14920191704249139527680000000000000000000000000) * (6871947673600000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-33303245972373745507666621068432720890809336577) (14920191704249139527680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (891115561211455742717) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4510465612394675772328040556008046859942784534981) (1909784538143889859543040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (7021266684352536248320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (224680533899281159946240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-15672115729704044668364639832547187973356877487 : Int) * (13743895347200000000000) - (1782231088910425472487) * (7021266684352536248320000000000000000000000000)) * (224680533899281159946240000000000000000000000000) = (-530643011971012376347834761029255143998738438959) * (7021266684352536248320000000000000000000000000) * (13743895347200000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-15672115729704044668364639832547187973356877487) (7021266684352536248320000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1782231088910425472487) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-530643011971012376347834761029255143998738438959) (224680533899281159946240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082E0.g q11EdgeS005G014082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G014082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F00.g q11EdgeS005G014082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P07.g q11EdgeS005G014082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4510465612394675772328040556008046859942784534981) (1909784538143889859543040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-530643011971012376347834761029255143998738438959) (224680533899281159946240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (51539607552000000000000) + (28441889043676808210257) * (1)) * (51539607552000000000000) = (28441889043676808210257) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (28441889043676808210257) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (28441889043676808210257) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (68719476736000000000000) + (37922518813371986646619) * (1)) * (68719476736000000000000) = (37922518813371986646619) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (37922518813371986646619) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (37922518813371986646619) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28441889043676808210257) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (37922518813371986646619) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((28441889043676808210257 : Int) * (41231686041600000000000) + (9620696422577787642853) * (51539607552000000000000)) * (68719476736000000000000) = (53957012762532057018431) * (51539607552000000000000) * (41231686041600000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (28441889043676808210257) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (9620696422577787642853) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (53957012762532057018431) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((37922518813371986646619 : Int) * (82463372083200000000000) + (19241392850828659765253) * (68719476736000000000000)) * (412316860416000000000000) = (323742077134375218705979) * (68719476736000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (37922518813371986646619) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (19241392850828659765253) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (323742077134375218705979) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F02.g q11EdgeS005G014082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (53957012762532057018431) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (323742077134375218705979) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((53957012762532057018431 : Int) * (549755813888000000000000) + (3318985785267938800157) * (68719476736000000000000)) * (109951162777600000000000) = (86995017577104878989521) * (68719476736000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (53957012762532057018431) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3318985785267938800157) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (86995017577104878989521) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((323742077134375218705979 : Int) * (109951162777600000000000) + (663797157201605218341) * (412316860416000000000000)) * (1649267441664000000000000) = (1304925265895524953099031) * (412316860416000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (323742077134375218705979) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (663797157201605218341) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1304925265895524953099031) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F02.g q11EdgeS005G014082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F03.g q11EdgeS005G014082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (86995017577104878989521) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (1304925265895524953099031) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((86995017577104878989521 : Int) * (1) + (0) * (109951162777600000000000)) * (109951162777600000000000) = (86995017577104878989521) * (109951162777600000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (86995017577104878989521) (109951162777600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (86995017577104878989521) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((1304925265895524953099031 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1304925265895524953099031) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (1304925265895524953099031) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1304925265895524953099031) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F02.g q11EdgeS005G014082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F03.g q11EdgeS005G014082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F04.g q11EdgeS005G014082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (86995017577104878989521) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (1304925265895524953099031) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (1909784538143889859543040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (91669657830906713258065920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-4510465612394675772328040556008046859942784534981 : Int) * (1649267441664000000000000) - (1304925265895524953099031) * (1909784538143889859543040000000000000000000000000)) * (91669657830906713258065920000000000000000000000000) = (-289032764776731834040483418222994444759469233850963) * (1909784538143889859543040000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-4510465612394675772328040556008046859942784534981) (1909784538143889859543040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1304925265895524953099031) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-289032764776731834040483418222994444759469233850963) (91669657830906713258065920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (224680533899281159946240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (1797444271194249279569920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-530643011971012376347834761029255143998738438959 : Int) * (109951162777600000000000) - (86995017577104878989521) * (224680533899281159946240000000000000000000000000)) * (1797444271194249279569920000000000000000000000000) = (-5667309100814018189633022453660606965667886027297) * (224680533899281159946240000000000000000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-530643011971012376347834761029255143998738438959) (224680533899281159946240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (86995017577104878989521) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5667309100814018189633022453660606965667886027297) (1797444271194249279569920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082E0.g q11EdgeS005G014082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G014082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F00.g q11EdgeS005G014082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P07.g q11EdgeS005G014082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F02.g q11EdgeS005G014082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F03.g q11EdgeS005G014082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F04.g q11EdgeS005G014082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-289032764776731834040483418222994444759469233850963) (91669657830906713258065920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5667309100814018189633022453660606965667886027297) (1797444271194249279569920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (274877906944) - (-56540278009) * (51539607552000000000000)) * (51539607552000000000000) = (15063315697112958314171) * (51539607552000000000000) * (274877906944) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-56540278009) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (15063315697112958314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-226161112119) * (103079215104000000000000)) * (103079215104000000000000) = (30126631402091719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-226161112119) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (30126631402091719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G014082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15063315697112958314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (30126631402091719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (15063315697112958314171)) * (25769803776000000000000) = (15063315697112958314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (15063315697112958314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15063315697112958314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (30126631402091719454039)) * (51539607552000000000000) = (30126631402091719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (30126631402091719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (30126631402091719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G014082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15063315697112958314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (30126631402091719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (91669657830906713258065920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (91669657830906713258065920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-289032764776731834040483418222994444759469233850963 : Int) * (51539607552000000000000) - (30126631402091719454039) * (91669657830906713258065920000000000000000000000000)) * (91669657830906713258065920000000000000000000000000) = (-342616758202394410663846279408220210932867671350963) * (91669657830906713258065920000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-289032764776731834040483418222994444759469233850963) (91669657830906713258065920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (30126631402091719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-342616758202394410663846279408220210932867671350963) (91669657830906713258065920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (1797444271194249279569920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (5392332813582747838709760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-5667309100814018189633022453660606965667886027297 : Int) * (25769803776000000000000) - (15063315697112958314171) * (1797444271194249279569920000000000000000000000000)) * (5392332813582747838709760000000000000000000000000) = (-20153926914893363951787432604604433737863033081891) * (1797444271194249279569920000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-5667309100814018189633022453660606965667886027297) (1797444271194249279569920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (15063315697112958314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-20153926914893363951787432604604433737863033081891) (5392332813582747838709760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082E0.g q11EdgeS005G014082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G014082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F00.g q11EdgeS005G014082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P07.g q11EdgeS005G014082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F02.g q11EdgeS005G014082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F03.g q11EdgeS005G014082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F04.g q11EdgeS005G014082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G014082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-342616758202394410663846279408220210932867671350963) (91669657830906713258065920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-20153926914893363951787432604604433737863033081891) (5392332813582747838709760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G014082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-342616758202394410663846279408220210932867671350963) (91669657830906713258065920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-20153926914893363951787432604604433737863033081891) (5392332813582747838709760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G014082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082E0.g q11EdgeS005G014082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G014082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F00.g q11EdgeS005G014082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P07.g q11EdgeS005G014082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F02.g q11EdgeS005G014082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F03.g q11EdgeS005G014082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F04.g q11EdgeS005G014082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G014082FS48.v))) q11EdgeS005G014082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082E0.g q11EdgeS005G014082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G014082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F00.g q11EdgeS005G014082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P00.g q11EdgeS005G014082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P01.g q11EdgeS005G014082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P02.g q11EdgeS005G014082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P03.g q11EdgeS005G014082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P04.g q11EdgeS005G014082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P05.g q11EdgeS005G014082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P06.g q11EdgeS005G014082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082P07.g q11EdgeS005G014082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F01.g q11EdgeS005G014082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F02.g q11EdgeS005G014082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F03.g q11EdgeS005G014082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G014082F04.g q11EdgeS005G014082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G014082FS48.v))) = q11EdgeS005G014082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G014082DCore_exact : q11DIcore q11EdgeS005G014082Xp q11EdgeS005G014082Yp q11EdgeS005G014082PE q11EdgeS005G014082FE q11EdgeS005G014082E0 q11EdgeS005G014082E2 q11LiteralS005G014082FS48 = q11EdgeS005G014082D := by
  refine q11DICore082_exact q11EdgeS005G014082Xp q11EdgeS005G014082Yp q11EdgeS005G014082PE q11EdgeS005G014082FE q11EdgeS005G014082E0 q11EdgeS005G014082E2 q11LiteralS005G014082FS48 q11EdgeGlobals082L11 q11EdgeS005G014082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G014082Xp = N3.frac (-55266901350825000) (45532811597440001) := by simp only [q11EdgeS005G014082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G014082Yp = N3.frac (-3270763855813760229) (9106562319488000200) := by simp only [q11EdgeS005G014082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G014082FS48.c0 = N3.frac (-36744287186267849695539628999278320551505048051498642418614359136815341327307943654530569730924754461170695592485216790504049398496197055039818818760032031286362229652322222428280685716294476269788468380027311232060207347818410423065735896371769032314907796982442622716534032485928620139115411664508058082945899842012410484750183186942026874671059685928308742126708227667822612750816659941014344309155879335623618655849037225797574986289171691731074272987389878640783724268032887292363558940375560889360978525387250686150620850413800085407526478817144187414538227267355486390279444622296817665042508282332350583608073053473418885587936242791186650842747013805990568585718713549754598800916213624692524637948213664346847027445675176651990081684485732934800913315995903289279147286483977144582522879999) (39771729667332179201242714745947518484528851734294133135115006637222985639270886125006006112227378192400786788930460969174824998670559835264886737724001379022020772590573056473579634367978177611912614777972461783362053769105549520385079241649569483861105824154851486081531296180984989515314790213860165750709994201348594298948722360975932740033237837395731546594422663239621061142916955003703265424501221574534619204768177912957452120033745780344271195441801022941373711530499867378893712871572063163930553726394833947949508486836507360446865542108509720119872019472974731643487231189316847663921320497127421066125123118058574183569949278144401387044484698539949842889335954050410073514483627999787207457932628005362086776663433294348780292835109378533313839542130699000961789673588022855417477120001) := by simp only [q11LiteralS005G014082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G014082FS48.c1 = N3.frac (-133219420873172756848929587629587276274830931598826569369057310057742098114836207190362126150958076865567288647330983097143680789225050739026590350942049829479156849663864658942684911084716713557447537595830261316674530288818973355215493683216366184979390591655172979220438672388818733905189362890200478645162211537010705736760673569623150995002002158929094652829563209624520439928417864477977318682048657950314548654336021869741890867765955102263907981736610113459950680959171150671133067486157363906129360865938124379426992027423372172150886353392525937654703202500123059177216267290408985634645482323376625086826346361647307938610186280410587807251222559957442016954280802059007527359789762086911320366765793148236597618670336205870719547234194764620112722116810956100176645231096514547042200055438988801874560001) (1810918673846951202010982304976768074136658819409072647115567695013662470426142613281404695967368416955237600606971823031715522976810268623871489416407292805463158283358012760636567435274728043712165237640477250451029684664807812539307734894464438056213315829790634892999791098995354993336778265327002288239158921745446175693408053266309907290829169349578930324765233372509736008941751709724491824986082790139682471198864215956385535508523967788876414317422750826217031875382104355043785114615685221809038208180014867756252127731810975868447448533122024502054619303777337497504666624716212289029809662716130288046420672159506367008007484051940139368974813191269837485952160587036721627044037167211791184076334025155935617223568448014578745193354281997272876205608562484273086340694545760089622360130470238801874560001) := by simp only [q11LiteralS005G014082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G014082FS48.s0 = N3.frac (15219981600002771449063627388113709922141443661375729611534110398903109957272245238058200885486085987289921129126350421138478671829102793428507809050182207135304475168387458582522021799386897181568724533326491787473423234515718265806878899959526271894300848197274602079745986639209912179143604355585895590977332958502986040477655219463305057862414139171555862534049079654525948645175348669825293527531431220207323469862597318557954305679060011899515255473600836126304244884833361358775072339951702665168390536936093109812599548324957142905513836340959923742856995675207897257214234613725841090881113237268101719952585221614299552343262522933861912488635108730263068613110489937461115751858384255313629545894872366506809378614806347141339343718248483797447743997867876491480727978842568574988000000000) (39771729667332179201242714745947518484528851734294133135115006637222985639270886125006006112227378192400786788930460969174824998670559835264886737724001379022020772590573056473579634367978177611912614777972461783362053769105549520385079241649569483861105824154851486081531296180984989515314790213860165750709994201348594298948722360975932740033237837395731546594422663239621061142916955003703265424501221574534619204768177912957452120033745780344271195441801022941373711530499867378893712871572063163930553726394833947949508486836507360446865542108509720119872019472974731643487231189316847663921320497127421066125123118058574183569949278144401387044484698539949842889335954050410073514483627999787207457932628005362086776663433294348780292835109378533313839542130699000961789673588022855417477120001) := by simp only [q11LiteralS005G014082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G014082FS48.s1 = N3.frac (-1806011912803959575859397719024839925533781744135761293740101284317907066782551458054898497691300462243352966816194319288558961283147617571285394229382167900189173959794726374683130580927815023242597616525110587843029712299395063564853858270989609216953885104575033523326210975751884862959879198914790954911533949201943285190137944591452691649116767868864287481027778911901905486614534830057413619426370672743756981778714063107588064995934649048602699738520623452041993401098335045897457275028656738633248189022725875768040951166223418402599127576286409728045612317491869243618517535543893378522486814962779855755250939364396708600683170528690972542197140331177810549973073382029292825764312043311286150361864197541320820037112728874734304381845639680251234883725495213424272332319737568095687060375386780300250000000) (1810918673846951202010982304976768074136658819409072647115567695013662470426142613281404695967368416955237600606971823031715522976810268623871489416407292805463158283358012760636567435274728043712165237640477250451029684664807812539307734894464438056213315829790634892999791098995354993336778265327002288239158921745446175693408053266309907290829169349578930324765233372509736008941751709724491824986082790139682471198864215956385535508523967788876414317422750826217031875382104355043785114615685221809038208180014867756252127731810975868447448533122024502054619303777337497504666624716212289029809662716130288046420672159506367008007484051940139368974813191269837485952160587036721627044037167211791184076334025155935617223568448014578745193354281997272876205608562484273086340694545760089622360130470238801874560001) := by simp only [q11LiteralS005G014082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G014082FS48.v.lo = N3.frac (-226161112119) (1099511627776) := by simp only [q11LiteralS005G014082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G014082FS48.v.hi = N3.frac (-56540278009) (274877906944) := by simp only [q11LiteralS005G014082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G014082FS48.d.lo = N3.frac (26845783675) (137438953472) := by simp only [q11LiteralS005G014082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G014082FS48.d.hi = N3.frac (107383135121) (549755813888) := by simp only [q11LiteralS005G014082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G014082P00.g.lo = N3.frac (29905114807) (549755813888) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G014082P00.g.hi = N3.frac (59810229753) (1099511627776) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G014082P00.l.lo = N3.frac (377522867447) (2199023255552) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G014082P00.l.hi = N3.frac (377522868019) (2199023255552) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G014082P00.a.lo = N3.frac (28418385301) (68719476736) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G014082P00.a.hi = N3.frac (227347082409) (549755813888) := by simp only [q11EdgeS005G014082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G014082PE.getD 0 dflt).g.lo = q11EdgeS005G014082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G014082PE.getD 0 dflt).g.lo = N3.frac (29905114807) (549755813888) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G014082PE.getD 0 dflt).g.hi = q11EdgeS005G014082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G014082PE.getD 0 dflt).g.hi = N3.frac (59810229753) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G014082PE.getD 0 dflt).l.lo = q11EdgeS005G014082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G014082PE.getD 0 dflt).l.lo = N3.frac (377522867447) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G014082PE.getD 0 dflt).l.hi = q11EdgeS005G014082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G014082PE.getD 0 dflt).l.hi = N3.frac (377522868019) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G014082PE.getD 0 dflt).a.lo = q11EdgeS005G014082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G014082PE.getD 0 dflt).a.lo = N3.frac (28418385301) (68719476736) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G014082PE.getD 0 dflt).a.hi = q11EdgeS005G014082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G014082PE.getD 0 dflt).a.hi = N3.frac (227347082409) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-55266901350825000 : Int) * 1 < (0 : Int) * 45532811597440001 := by decide +kernel
  have hBridge38 : q11EdgeS005G014082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-55266901350825000 : Int) * (377522868019 : Int) * (12515963949179796583501266944 : Int) = (-2608064888060824911470709375 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) = N3.frac (-2608064888060824911470709375) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-55266901350825000 : Int) * (377522867447 : Int) * (12515963949179796583501266944 : Int) = (-2608064884109241464886721875 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) = N3.frac (-2608064884109241464886721875) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (9106562319488000200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-3270763855813760229 : Int) * 1 < (0 : Int) * 9106562319488000200 := by decide +kernel
  have hBridge52 : q11EdgeS005G014082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-3270763855813760229 : Int) * (227347082409 : Int) * (5006385579671918633400506777600 : Int) = (-743598619868069540538629711661 : Int) * 9106562319488000200 * 549755813888 := by decide +kernel
  have hBridge57 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi) = N3.frac (-743598619868069540538629711661) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (625798197458989829175063347200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-3270763855813760229 : Int) * (28418385301 : Int) * (625798197458989829175063347200 : Int) = (-92949827483099847085351993929 : Int) * 9106562319488000200 * 68719476736 := by decide +kernel
  have hBridge62 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo) = N3.frac (-92949827483099847085351993929) (625798197458989829175063347200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-2608064888060824911470709375 : Int) * 5006385579671918633400506777600 + (-743598619868069540538629711661 : Int) * 12515963949179796583501266944) * (5006385579671918633400506777600 : Int) = (-1786824575092399505126913461661 : Int) * 12515963949179796583501266944 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) = N3.frac (-1786824575092399505126913461661) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (625798197458989829175063347200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (625798197458989829175063347200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-2608064884109241464886721875 : Int) * 625798197458989829175063347200 + (-92949827483099847085351993929 : Int) * 12515963949179796583501266944) * (625798197458989829175063347200 : Int) = (-223353071688561920329688087679 : Int) * 12515963949179796583501266944 * 625798197458989829175063347200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) = N3.frac (-223353071688561920329688087679) (625798197458989829175063347200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G014082P01.g.lo = N3.frac (9734467419) (274877906944) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G014082P01.g.hi = N3.frac (38937869683) (1099511627776) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G014082P01.l.lo = N3.frac (293547353185) (2199023255552) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G014082P01.l.hi = N3.frac (293547353205) (2199023255552) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G014082P01.a.lo = N3.frac (344382997335) (1099511627776) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G014082P01.a.hi = N3.frac (344382997337) (1099511627776) := by simp only [q11EdgeS005G014082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G014082PE.getD 1 dflt).g.lo = q11EdgeS005G014082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G014082PE.getD 1 dflt).g.lo = N3.frac (9734467419) (274877906944) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G014082PE.getD 1 dflt).g.hi = q11EdgeS005G014082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G014082PE.getD 1 dflt).g.hi = N3.frac (38937869683) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G014082PE.getD 1 dflt).l.lo = q11EdgeS005G014082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G014082PE.getD 1 dflt).l.lo = N3.frac (293547353185) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G014082PE.getD 1 dflt).l.hi = q11EdgeS005G014082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G014082PE.getD 1 dflt).l.hi = N3.frac (293547353205) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G014082PE.getD 1 dflt).a.lo = q11EdgeS005G014082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G014082PE.getD 1 dflt).a.lo = N3.frac (344382997335) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G014082PE.getD 1 dflt).a.hi = q11EdgeS005G014082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G014082PE.getD 1 dflt).a.hi = N3.frac (344382997337) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (736233173481164504911839232 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-55266901350825000 : Int) * (293547353205 : Int) * (736233173481164504911839232 : Int) = (-119290092730709690390765625 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) = N3.frac (-119290092730709690390765625) (736233173481164504911839232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-55266901350825000 : Int) * (293547353185 : Int) * (12515963949179796583501266944 : Int) = (-2027931576283897483265953125 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) = N3.frac (-2027931576283897483265953125) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-3270763855813760229 : Int) * (344382997337 : Int) * (10012771159343837266801013555200 : Int) = (-1126395460246666040911663510173 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi) = N3.frac (-1126395460246666040911663510173) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (2002554231868767453360202711040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-3270763855813760229 : Int) * (344382997335 : Int) * (2002554231868767453360202711040 : Int) = (-225279092048024902640007197943 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo) = N3.frac (-225279092048024902640007197943) (2002554231868767453360202711040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (736233173481164504911839232 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-119290092730709690390765625 : Int) * 10012771159343837266801013555200 + (-1126395460246666040911663510173 : Int) * 736233173481164504911839232) * (10012771159343837266801013555200 : Int) = (-2748740721384317830226076010173 : Int) * 736233173481164504911839232 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) = N3.frac (-2748740721384317830226076010173) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (2002554231868767453360202711040 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (2002554231868767453360202711040 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-2027931576283897483265953125 : Int) * 2002554231868767453360202711040 + (-225279092048024902640007197943 : Int) * 12515963949179796583501266944) * (2002554231868767453360202711040 : Int) = (-549748144253448499962559697943 : Int) * 12515963949179796583501266944 * 2002554231868767453360202711040 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) = N3.frac (-549748144253448499962559697943) (2002554231868767453360202711040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G014082P02.g.lo = N3.frac (11336698845) (549755813888) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G014082P02.g.hi = N3.frac (11336698847) (549755813888) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G014082P02.l.lo = N3.frac (230835763901) (2199023255552) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G014082P02.l.hi = N3.frac (3606808811) (34359738368) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G014082P02.a.lo = N3.frac (226434123117) (1099511627776) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G014082P02.a.hi = N3.frac (226434123119) (1099511627776) := by simp only [q11EdgeS005G014082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G014082PE.getD 2 dflt).g.lo = q11EdgeS005G014082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G014082PE.getD 2 dflt).g.lo = N3.frac (11336698845) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G014082PE.getD 2 dflt).g.hi = q11EdgeS005G014082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G014082PE.getD 2 dflt).g.hi = N3.frac (11336698847) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G014082PE.getD 2 dflt).l.lo = q11EdgeS005G014082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G014082PE.getD 2 dflt).l.lo = N3.frac (230835763901) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G014082PE.getD 2 dflt).l.hi = q11EdgeS005G014082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G014082PE.getD 2 dflt).l.hi = N3.frac (3606808811) (34359738368) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G014082PE.getD 2 dflt).a.lo = q11EdgeS005G014082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G014082PE.getD 2 dflt).a.lo = N3.frac (226434123117) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G014082PE.getD 2 dflt).a.hi = q11EdgeS005G014082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G014082PE.getD 2 dflt).a.hi = N3.frac (226434123119) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (195561936705934321617207296 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-55266901350825000 : Int) * (3606808811 : Int) * (195561936705934321617207296 : Int) = (-24917143343602926514884375 : Int) * 45532811597440001 * 34359738368 := by decide +kernel
  have hBridge143 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) = N3.frac (-24917143343602926514884375) (195561936705934321617207296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-55266901350825000 : Int) * (230835763901 : Int) * (12515963949179796583501266944 : Int) = (-1594697173969862208946040625 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) = N3.frac (-1594697173969862208946040625) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-3270763855813760229 : Int) * (226434123119 : Int) * (10012771159343837266801013555200 : Int) = (-740612545620508147627731634251 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi) = N3.frac (-740612545620508147627731634251) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (588986538784931603929471385600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-3270763855813760229 : Int) * (226434123117 : Int) * (588986538784931603929471385600 : Int) = (-43565443859645095289182594929 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo) = N3.frac (-43565443859645095289182594929) (588986538784931603929471385600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (195561936705934321617207296 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-24917143343602926514884375 : Int) * 10012771159343837266801013555200 + (-740612545620508147627731634251 : Int) * 195561936705934321617207296) * (10012771159343837266801013555200 : Int) = (-2016370284812977985189811634251 : Int) * 195561936705934321617207296 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) = N3.frac (-2016370284812977985189811634251) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (588986538784931603929471385600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-1594697173969862208946040625 : Int) * 588986538784931603929471385600 + (-43565443859645095289182594929 : Int) * 12515963949179796583501266944) * (10012771159343837266801013555200 : Int) = (-2016370284789856387072936613793 : Int) * 12515963949179796583501266944 * 588986538784931603929471385600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) = N3.frac (-2016370284789856387072936613793) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G014082P03.g.lo = N3.frac (2388287531) (274877906944) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G014082P03.g.hi = N3.frac (9553150127) (1099511627776) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G014082P03.l.lo = N3.frac (24191058609) (274877906944) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G014082P03.l.hi = N3.frac (96764234437) (1099511627776) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G014082P03.a.lo = N3.frac (102974007459) (1099511627776) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G014082P03.a.hi = N3.frac (102974007461) (1099511627776) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G014082PE.getD 3 dflt).g.lo = q11EdgeS005G014082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G014082PE.getD 3 dflt).g.lo = N3.frac (2388287531) (274877906944) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G014082PE.getD 3 dflt).g.hi = q11EdgeS005G014082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G014082PE.getD 3 dflt).g.hi = N3.frac (9553150127) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G014082PE.getD 3 dflt).l.lo = q11EdgeS005G014082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G014082PE.getD 3 dflt).l.lo = N3.frac (24191058609) (274877906944) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G014082PE.getD 3 dflt).l.hi = q11EdgeS005G014082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G014082PE.getD 3 dflt).l.hi = N3.frac (96764234437) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G014082PE.getD 3 dflt).a.lo = q11EdgeS005G014082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G014082PE.getD 3 dflt).a.lo = N3.frac (102974007459) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G014082PE.getD 3 dflt).a.hi = q11EdgeS005G014082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G014082PE.getD 3 dflt).a.hi = N3.frac (102974007461) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-55266901350825000 : Int) * (96764234437 : Int) * (6257981974589898291750633472 : Int) = (-668482424864722785420065625 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge191 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) = N3.frac (-668482424864722785420065625) (6257981974589898291750633472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-55266901350825000 : Int) * (24191058609 : Int) * (1564495493647474572937658368 : Int) = (-167120606214453605687803125 : Int) * 45532811597440001 * 274877906944 := by decide +kernel
  have hBridge196 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) = N3.frac (-167120606214453605687803125) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-3270763855813760229 : Int) * (102974007461 : Int) * (10012771159343837266801013555200 : Int) = (-336803661691735274047511068569 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi) = N3.frac (-336803661691735274047511068569) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-3270763855813760229 : Int) * (102974007459 : Int) * (10012771159343837266801013555200 : Int) = (-336803661685193746335883548111 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo) = N3.frac (-336803661685193746335883548111) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-668482424864722785420065625 : Int) * 10012771159343837266801013555200 + (-336803661691735274047511068569 : Int) * 6257981974589898291750633472) * (10012771159343837266801013555200 : Int) = (-1406375541475291730719616068569 : Int) * 6257981974589898291750633472 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) = N3.frac (-1406375541475291730719616068569) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-167120606214453605687803125 : Int) * 10012771159343837266801013555200 + (-336803661685193746335883548111 : Int) * 1564495493647474572937658368) * (10012771159343837266801013555200 : Int) = (-1406375541457696822737823548111 : Int) * 1564495493647474572937658368 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) = N3.frac (-1406375541457696822737823548111) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G014082P04.g.lo = N3.frac (-2105275621) (1099511627776) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G014082P04.g.hi = N3.frac (-1052637809) (549755813888) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G014082P04.l.lo = N3.frac (46089298487) (549755813888) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G014082P04.l.hi = N3.frac (92178596975) (1099511627776) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G014082P04.a.lo = N3.frac (-23134836119) (1099511627776) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G014082P04.a.hi = N3.frac (-23134836117) (1099511627776) := by simp only [q11EdgeS005G014082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G014082PE.getD 4 dflt).g.lo = q11EdgeS005G014082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G014082PE.getD 4 dflt).g.lo = N3.frac (-2105275621) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G014082PE.getD 4 dflt).g.hi = q11EdgeS005G014082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G014082PE.getD 4 dflt).g.hi = N3.frac (-1052637809) (549755813888) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G014082PE.getD 4 dflt).l.lo = q11EdgeS005G014082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G014082PE.getD 4 dflt).l.lo = N3.frac (46089298487) (549755813888) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G014082PE.getD 4 dflt).l.hi = q11EdgeS005G014082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G014082PE.getD 4 dflt).l.hi = N3.frac (92178596975) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G014082PE.getD 4 dflt).a.lo = q11EdgeS005G014082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G014082PE.getD 4 dflt).a.lo = N3.frac (-23134836119) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G014082PE.getD 4 dflt).a.hi = q11EdgeS005G014082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G014082PE.getD 4 dflt).a.hi = N3.frac (-23134836117) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-55266901350825000 : Int) * (92178596975 : Int) * (6257981974589898291750633472 : Int) = (-636803178209347594844296875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) = N3.frac (-636803178209347594844296875) (6257981974589898291750633472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-55266901350825000 : Int) * (46089298487 : Int) * (3128990987294949145875316736 : Int) = (-318401589101219616087721875 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge244 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) = N3.frac (-318401589101219616087721875) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-3270763855813760229 : Int) * (-23134836117 : Int) * (10012771159343837266801013555200 : Int) = (75668585781658360571447390793 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi) = N3.frac (75668585781658360571447390793) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-3270763855813760229 : Int) * (-23134836119 : Int) * (10012771159343837266801013555200 : Int) = (75668585788199888283074911251 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo) = N3.frac (75668585788199888283074911251) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-636803178209347594844296875 : Int) * 10012771159343837266801013555200 + (75668585781658360571447390793 : Int) * 6257981974589898291750633472) * (10012771159343837266801013555200 : Int) = (-943216499353297791179427609207 : Int) * 6257981974589898291750633472 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) = N3.frac (-943216499353297791179427609207) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (588986538784931603929471385600 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-318401589101219616087721875 : Int) * 10012771159343837266801013555200 + (75668585788199888283074911251 : Int) * 3128990987294949145875316736) * (588986538784931603929471385600 : Int) = (-55483323490335463717507946397 : Int) * 3128990987294949145875316736 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) = N3.frac (-55483323490335463717507946397) (588986538784931603929471385600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G014082P05.g.lo = N3.frac (-1761739193) (137438953472) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G014082P05.g.hi = N3.frac (-14093913541) (1099511627776) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G014082P05.l.lo = N3.frac (51006562103) (549755813888) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G014082P05.l.hi = N3.frac (102013124207) (1099511627776) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G014082P05.a.lo = N3.frac (-74320231395) (549755813888) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G014082P05.a.hi = N3.frac (-37160115697) (274877906944) := by simp only [q11EdgeS005G014082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G014082PE.getD 5 dflt).g.lo = q11EdgeS005G014082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G014082PE.getD 5 dflt).g.lo = N3.frac (-1761739193) (137438953472) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G014082PE.getD 5 dflt).g.hi = q11EdgeS005G014082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G014082PE.getD 5 dflt).g.hi = N3.frac (-14093913541) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G014082PE.getD 5 dflt).l.lo = q11EdgeS005G014082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G014082PE.getD 5 dflt).l.lo = N3.frac (51006562103) (549755813888) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G014082PE.getD 5 dflt).l.hi = q11EdgeS005G014082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G014082PE.getD 5 dflt).l.hi = N3.frac (102013124207) (1099511627776) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G014082PE.getD 5 dflt).a.lo = q11EdgeS005G014082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G014082PE.getD 5 dflt).a.lo = N3.frac (-74320231395) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G014082PE.getD 5 dflt).a.hi = q11EdgeS005G014082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G014082PE.getD 5 dflt).a.hi = N3.frac (-37160115697) (274877906944) := hBridge281.trans hBridge270
  have hInt283 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-55266901350825000 : Int) * (102013124207 : Int) * (6257981974589898291750633472 : Int) = (-704743659004715850865096875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge287 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) = N3.frac (-704743659004715850865096875) (6257981974589898291750633472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-55266901350825000 : Int) * (51006562103 : Int) * (3128990987294949145875316736 : Int) = (-352371829498903744098121875 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge292 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) = N3.frac (-352371829498903744098121875) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-3270763855813760229 : Int) * (-37160115697 : Int) * (2503192789835959316700253388800 : Int) = (121541963299605156194257214613 : Int) * 9106562319488000200 * 274877906944 := by decide +kernel
  have hBridge297 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi) = N3.frac (121541963299605156194257214613) (2503192789835959316700253388800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-3270763855813760229 : Int) * (-74320231395 : Int) * (1001277115934383726680101355520 : Int) = (48616785320496215248865637891 : Int) * 9106562319488000200 * 549755813888 := by decide +kernel
  have hBridge302 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo) = N3.frac (48616785320496215248865637891) (1001277115934383726680101355520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-704743659004715850865096875 : Int) * 2503192789835959316700253388800 + (121541963299605156194257214613 : Int) * 6257981974589898291750633472) * (2503192789835959316700253388800 : Int) = (-160355500302281184151781535387 : Int) * 6257981974589898291750633472 * 2503192789835959316700253388800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) = N3.frac (-160355500302281184151781535387) (2503192789835959316700253388800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-352371829498903744098121875 : Int) * 1001277115934383726680101355520 + (48616785320496215248865637891 : Int) * 3128990987294949145875316736) * (1001277115934383726680101355520 : Int) = (-64142200119152982862533362109 : Int) * 3128990987294949145875316736 * 1001277115934383726680101355520 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) = N3.frac (-64142200119152982862533362109) (1001277115934383726680101355520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G014082P06.g.lo = N3.frac (-28179574561) (1099511627776) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G014082P06.g.hi = N3.frac (-28179574557) (1099511627776) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G014082P06.l.lo = N3.frac (251041273475) (2199023255552) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G014082P06.l.hi = N3.frac (31380159185) (274877906944) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G014082P06.a.lo = N3.frac (-135190848469) (549755813888) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G014082P06.a.hi = N3.frac (-33797712117) (137438953472) := by simp only [q11EdgeS005G014082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G014082PE.getD 6 dflt).g.lo = q11EdgeS005G014082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G014082PE.getD 6 dflt).g.lo = N3.frac (-28179574561) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G014082PE.getD 6 dflt).g.hi = q11EdgeS005G014082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G014082PE.getD 6 dflt).g.hi = N3.frac (-28179574557) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G014082PE.getD 6 dflt).l.lo = q11EdgeS005G014082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G014082PE.getD 6 dflt).l.lo = N3.frac (251041273475) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G014082PE.getD 6 dflt).l.hi = q11EdgeS005G014082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G014082PE.getD 6 dflt).l.hi = N3.frac (31380159185) (274877906944) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G014082PE.getD 6 dflt).a.lo = q11EdgeS005G014082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G014082PE.getD 6 dflt).a.lo = N3.frac (-135190848469) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G014082PE.getD 6 dflt).a.hi = q11EdgeS005G014082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G014082PE.getD 6 dflt).a.hi = N3.frac (-33797712117) (137438953472) := hBridge329.trans hBridge318
  have hInt331 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-55266901350825000 : Int) * (31380159185 : Int) * (1564495493647474572937658368 : Int) = (-216785520256322503884703125 : Int) * 45532811597440001 * 274877906944 := by decide +kernel
  have hBridge335 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) = N3.frac (-216785520256322503884703125) (1564495493647474572937658368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-55266901350825000 : Int) * (251041273475 : Int) * (12515963949179796583501266944 : Int) = (-1734284162016038217733359375 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) = N3.frac (-1734284162016038217733359375) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-3270763855813760229 : Int) * (-33797712117 : Int) * (1251596394917979658350126694400 : Int) = (110544335201482364987005994793 : Int) * 9106562319488000200 * 137438953472 := by decide +kernel
  have hBridge345 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi) = N3.frac (110544335201482364987005994793) (1251596394917979658350126694400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-3270763855813760229 : Int) * (-135190848469 : Int) * (5006385579671918633400506777600 : Int) = (442177340809200223803837739401 : Int) * 9106562319488000200 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo) = N3.frac (442177340809200223803837739401) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (1564495493647474572937658368 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-216785520256322503884703125 : Int) * 1251596394917979658350126694400 + (110544335201482364987005994793 : Int) * 1564495493647474572937658368) * (1251596394917979658350126694400 : Int) = (-62884081003575638120756505207 : Int) * 1564495493647474572937658368 * 1251596394917979658350126694400 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) = N3.frac (-62884081003575638120756505207) (1251596394917979658350126694400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-1734284162016038217733359375 : Int) * 5006385579671918633400506777600 + (442177340809200223803837739401 : Int) * 12515963949179796583501266944) * (5006385579671918633400506777600 : Int) = (-251536323997215063289506010599 : Int) * 12515963949179796583501266944 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) = N3.frac (-251536323997215063289506010599) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G014082P07.g.lo = N3.frac (-45975077293) (1099511627776) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G014082P07.g.hi = N3.frac (-2873442291) (68719476736) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G014082P07.l.lo = N3.frac (161033450883) (1099511627776) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G014082P07.l.hi = N3.frac (80516726237) (549755813888) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G014082P07.a.lo = N3.frac (-385736216127) (1099511627776) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G014082P07.a.hi = N3.frac (-96434054031) (274877906944) := by simp only [q11EdgeS005G014082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G014082PE.getD 7 dflt).g.lo = q11EdgeS005G014082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G014082PE.getD 7 dflt).g.lo = N3.frac (-45975077293) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G014082PE.getD 7 dflt).g.hi = q11EdgeS005G014082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G014082PE.getD 7 dflt).g.hi = N3.frac (-2873442291) (68719476736) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G014082PE.getD 7 dflt).l.lo = q11EdgeS005G014082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G014082PE.getD 7 dflt).l.lo = N3.frac (161033450883) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G014082PE.getD 7 dflt).l.hi = q11EdgeS005G014082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G014082PE.getD 7 dflt).l.hi = N3.frac (80516726237) (549755813888) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G014082PE.getD 7 dflt).a.lo = q11EdgeS005G014082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G014082PE.getD 7 dflt).a.lo = N3.frac (-385736216127) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G014082PE.getD 7 dflt).a.hi = q11EdgeS005G014082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G014082PE.getD 7 dflt).a.hi = N3.frac (-96434054031) (274877906944) := hBridge377.trans hBridge366
  have hInt379 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-55266901350825000 : Int) * (80516726237 : Int) * (3128990987294949145875316736 : Int) = (-556238745753957752386940625 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge383 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) = N3.frac (-556238745753957752386940625) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-55266901350825000 : Int) * (161033450883 : Int) * (6257981974589898291750633472 : Int) = (-1112477480516710498628559375 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) = N3.frac (-1112477480516710498628559375) (6257981974589898291750633472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-3270763855813760229 : Int) * (-96434054031 : Int) * (2503192789835959316700253388800 : Int) = (315413018394186047396664933099 : Int) * 9106562319488000200 * 274877906944 := by decide +kernel
  have hBridge393 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi) = N3.frac (315413018394186047396664933099) (2503192789835959316700253388800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-3270763855813760229 : Int) * (-385736216127 : Int) * (10012771159343837266801013555200 : Int) = (1261652073586556481154101013083 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo) = N3.frac (1261652073586556481154101013083) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-556238745753957752386940625 : Int) * 2503192789835959316700253388800 + (315413018394186047396664933099 : Int) * 3128990987294949145875316736) * (2503192789835959316700253388800 : Int) = (-129577978208980154512887566901 : Int) * 3128990987294949145875316736 * 2503192789835959316700253388800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)) = N3.frac (-129577978208980154512887566901) (2503192789835959316700253388800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-1112477480516710498628559375 : Int) * 10012771159343837266801013555200 + (1261652073586556481154101013083 : Int) * 6257981974589898291750633472) * (10012771159343837266801013555200 : Int) = (-518311895240180316651593986917 : Int) * 6257981974589898291750633472 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)) = N3.frac (-518311895240180316651593986917) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G014082P08.g.lo = N3.frac (-4302845607) (68719476736) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G014082P08.g.hi = N3.frac (-68845529665) (1099511627776) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G014082P08.l.lo = N3.frac (103161665961) (549755813888) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G014082P08.l.hi = N3.frac (206323332007) (1099511627776) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G014082P08.a.lo = N3.frac (-123222601253) (274877906944) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G014082P08.a.hi = N3.frac (-246445202505) (549755813888) := by simp only [q11EdgeS005G014082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G014082PE.getD 8 dflt).g.lo = q11EdgeS005G014082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G014082PE.getD 8 dflt).g.lo = N3.frac (-4302845607) (68719476736) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G014082PE.getD 8 dflt).g.hi = q11EdgeS005G014082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G014082PE.getD 8 dflt).g.hi = N3.frac (-68845529665) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G014082PE.getD 8 dflt).l.lo = q11EdgeS005G014082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G014082PE.getD 8 dflt).l.lo = N3.frac (103161665961) (549755813888) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G014082PE.getD 8 dflt).l.hi = q11EdgeS005G014082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G014082PE.getD 8 dflt).l.hi = N3.frac (206323332007) (1099511627776) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G014082PE.getD 8 dflt).a.lo = q11EdgeS005G014082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G014082PE.getD 8 dflt).a.lo = N3.frac (-123222601253) (274877906944) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G014082PE.getD 8 dflt).a.hi = q11EdgeS005G014082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G014082PE.getD 8 dflt).a.hi = N3.frac (-246445202505) (549755813888) := hBridge425.trans hBridge414
  have hInt427 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-55266901350825000 : Int) * (206323332007 : Int) * (6257981974589898291750633472 : Int) = (-1425356404550547907294471875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge431 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) = N3.frac (-1425356404550547907294471875) (6257981974589898291750633472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-55266901350825000 : Int) * (103161665961 : Int) * (3128990987294949145875316736 : Int) = (-712678201981668540220978125 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge436 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) = N3.frac (-712678201981668540220978125) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-3270763855813760229 : Int) * (-246445202505 : Int) * (1001277115934383726680101355520 : Int) = (161212812158411352240284034729 : Int) * 9106562319488000200 * 549755813888 := by decide +kernel
  have hBridge441 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi) = N3.frac (161212812158411352240284034729) (1001277115934383726680101355520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (147246634696232900982367846400 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-3270763855813760229 : Int) * (-123222601253 : Int) * (147246634696232900982367846400 : Int) = (23707766493980221325212762761 : Int) * 9106562319488000200 * 274877906944 := by decide +kernel
  have hBridge446 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo) = N3.frac (23707766493980221325212762761) (147246634696232900982367846400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-1425356404550547907294471875 : Int) * 1001277115934383726680101355520 + (161212812158411352240284034729 : Int) * 6257981974589898291750633472) * (1001277115934383726680101355520 : Int) = (-66844212569676312926831465271 : Int) * 6257981974589898291750633472 * 1001277115934383726680101355520 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi)) = N3.frac (-66844212569676312926831465271) (1001277115934383726680101355520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (147246634696232900982367846400 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-712678201981668540220978125 : Int) * 147246634696232900982367846400 + (23707766493980221325212762761 : Int) * 3128990987294949145875316736) * (2503192789835959316700253388800 : Int) = (-167110531187671069648165533063 : Int) * 3128990987294949145875316736 * 147246634696232900982367846400 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo)) = N3.frac (-167110531187671069648165533063) (2503192789835959316700253388800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G014082F00.g.lo = N3.frac (328832052745) (1099511627776) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G014082F00.g.hi = N3.frac (328832054541) (1099511627776) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G014082F00.l.lo = N3.frac (1087132952967) (2199023255552) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G014082F00.l.hi = N3.frac (1087132955889) (2199023255552) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G014082F00.a.lo = N3.frac (464971824459) (549755813888) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G014082F00.a.hi = N3.frac (116242956115) (137438953472) := by simp only [q11EdgeS005G014082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G014082FE.getD 0 dflt).g.lo = q11EdgeS005G014082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G014082FE.getD 0 dflt).g.lo = N3.frac (328832052745) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G014082FE.getD 0 dflt).g.hi = q11EdgeS005G014082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G014082FE.getD 0 dflt).g.hi = N3.frac (328832054541) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G014082FE.getD 0 dflt).l.lo = q11EdgeS005G014082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G014082FE.getD 0 dflt).l.lo = N3.frac (1087132952967) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G014082FE.getD 0 dflt).l.hi = q11EdgeS005G014082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G014082FE.getD 0 dflt).l.hi = N3.frac (1087132955889) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G014082FE.getD 0 dflt).a.lo = q11EdgeS005G014082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G014082FE.getD 0 dflt).a.lo = N3.frac (464971824459) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G014082FE.getD 0 dflt).a.hi = q11EdgeS005G014082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G014082FE.getD 0 dflt).a.hi = N3.frac (116242956115) (137438953472) := hBridge473.trans hBridge462
  have hInt475 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-55266901350825000 : Int) * (1087132955889 : Int) * (12515963949179796583501266944 : Int) = (-7510308728543518654844803125 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) = N3.frac (-7510308728543518654844803125) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-55266901350825000 : Int) * (1087132952967 : Int) * (12515963949179796583501266944 : Int) = (-7510308708357282936455971875 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) = N3.frac (-7510308708357282936455971875) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-3270763855813760229 : Int) * (116242956115 : Int) * (250319278983595931670025338880 : Int) = (-76040651870777423582555870067 : Int) * 9106562319488000200 * 137438953472 := by decide +kernel
  have hBridge489 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi) = N3.frac (-76040651870777423582555870067) (250319278983595931670025338880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-3270763855813760229 : Int) * (464971824459 : Int) * (5006385579671918633400506777600 : Int) = (-1520813037412277707795303641111 : Int) * 9106562319488000200 * 549755813888 := by decide +kernel
  have hBridge494 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo) = N3.frac (-1520813037412277707795303641111) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-7510308728543518654844803125 : Int) * 250319278983595931670025338880 + (-76040651870777423582555870067 : Int) * 12515963949179796583501266944) * (250319278983595931670025338880 : Int) = (-226246826441647796679451932567 : Int) * 12515963949179796583501266944 * 250319278983595931670025338880 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)) = N3.frac (-226246826441647796679451932567) (250319278983595931670025338880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-7510308708357282936455971875 : Int) * 5006385579671918633400506777600 + (-1520813037412277707795303641111 : Int) * 12515963949179796583501266944) * (5006385579671918633400506777600 : Int) = (-4524936520755190882377692391111 : Int) * 12515963949179796583501266944 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)) = N3.frac (-4524936520755190882377692391111) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G014082F01.g.lo = N3.frac (1108547126249) (1099511627776) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G014082F01.g.hi = N3.frac (1082565553) (1073741824) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G014082F01.l.lo = N3.frac (498948838437) (549755813888) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G014082F01.l.hi = N3.frac (997897676883) (1099511627776) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G014082F01.a.lo = N3.frac (153472413235) (137438953472) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G014082F01.a.hi = N3.frac (613889652941) (549755813888) := by simp only [q11EdgeS005G014082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G014082FE.getD 1 dflt).g.lo = q11EdgeS005G014082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G014082FE.getD 1 dflt).g.lo = N3.frac (1108547126249) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G014082FE.getD 1 dflt).g.hi = q11EdgeS005G014082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G014082FE.getD 1 dflt).g.hi = N3.frac (1082565553) (1073741824) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G014082FE.getD 1 dflt).l.lo = q11EdgeS005G014082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G014082FE.getD 1 dflt).l.lo = N3.frac (498948838437) (549755813888) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G014082FE.getD 1 dflt).l.hi = q11EdgeS005G014082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G014082FE.getD 1 dflt).l.hi = N3.frac (997897676883) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G014082FE.getD 1 dflt).a.lo = q11EdgeS005G014082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G014082FE.getD 1 dflt).a.lo = N3.frac (153472413235) (137438953472) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G014082FE.getD 1 dflt).a.hi = q11EdgeS005G014082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G014082FE.getD 1 dflt).a.hi = N3.frac (613889652941) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-55266901350825000 : Int) * (997897676883 : Int) * (6257981974589898291750633472 : Int) = (-6893839058313775259434809375 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) = N3.frac (-6893839058313775259434809375) (6257981974589898291750633472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-55266901350825000 : Int) * (498948838437 : Int) * (3128990987294949145875316736 : Int) = (-3446919529125799997707565625 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge532 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) = N3.frac (-3446919529125799997707565625) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-3270763855813760229 : Int) * (613889652941 : Int) * (5006385579671918633400506777600 : Int) = (-2007888088297476232112998683489 : Int) * 9106562319488000200 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi) = N3.frac (-2007888088297476232112998683489) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-3270763855813760229 : Int) * (153472413235 : Int) * (250319278983595931670025338880 : Int) = (-100394404414710273412859246163 : Int) * 9106562319488000200 * 137438953472 := by decide +kernel
  have hBridge542 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo) = N3.frac (-100394404414710273412859246163) (250319278983595931670025338880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-6893839058313775259434809375 : Int) * 5006385579671918633400506777600 + (-2007888088297476232112998683489 : Int) * 6257981974589898291750633472) * (5006385579671918633400506777600 : Int) = (-7522959334948496439660846183489 : Int) * 6257981974589898291750633472 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) = N3.frac (-7522959334948496439660846183489) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-3446919529125799997707565625 : Int) * 250319278983595931670025338880 + (-100394404414710273412859246163 : Int) * 3128990987294949145875316736) * (250319278983595931670025338880 : Int) = (-376147966744774273229464496163 : Int) * 3128990987294949145875316736 * 250319278983595931670025338880 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) = N3.frac (-376147966744774273229464496163) (250319278983595931670025338880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G014082F02.g.lo = N3.frac (286107281097) (137438953472) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G014082F02.g.hi = N3.frac (2288858249101) (1099511627776) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G014082F02.l.lo = N3.frac (673640234475) (549755813888) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G014082F02.l.hi = N3.frac (2694560938099) (2199023255552) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G014082F02.a.lo = N3.frac (684908448829) (549755813888) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G014082F02.a.hi = N3.frac (342454224415) (274877906944) := by simp only [q11EdgeS005G014082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G014082FE.getD 2 dflt).g.lo = q11EdgeS005G014082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G014082FE.getD 2 dflt).g.lo = N3.frac (286107281097) (137438953472) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G014082FE.getD 2 dflt).g.hi = q11EdgeS005G014082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G014082FE.getD 2 dflt).g.hi = N3.frac (2288858249101) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G014082FE.getD 2 dflt).l.lo = q11EdgeS005G014082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G014082FE.getD 2 dflt).l.lo = N3.frac (673640234475) (549755813888) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G014082FE.getD 2 dflt).l.hi = q11EdgeS005G014082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G014082FE.getD 2 dflt).l.hi = N3.frac (2694560938099) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G014082FE.getD 2 dflt).a.lo = q11EdgeS005G014082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G014082FE.getD 2 dflt).a.lo = N3.frac (684908448829) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G014082FE.getD 2 dflt).a.hi = q11EdgeS005G014082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G014082FE.getD 2 dflt).a.hi = N3.frac (342454224415) (274877906944) := hBridge569.trans hBridge558
  have hInt571 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-55266901350825000 : Int) * (2694560938099 : Int) * (12515963949179796583501266944 : Int) = (-18615004193712987788447709375 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) = N3.frac (-18615004193712987788447709375) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-55266901350825000 : Int) * (673640234475 : Int) * (3128990987294949145875316736 : Int) = (-4653751048084555904336484375 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge580 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) = N3.frac (-4653751048084555904336484375) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-3270763855813760229 : Int) * (342454224415 : Int) * (500638557967191863340050677760 : Int) = (-224017379897463229581393558207 : Int) * 9106562319488000200 * 274877906944 := by decide +kernel
  have hBridge585 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi) = N3.frac (-224017379897463229581393558207) (500638557967191863340050677760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-3270763855813760229 : Int) * (684908448829 : Int) * (5006385579671918633400506777600 : Int) = (-2240173798971361531958121821841 : Int) * 9106562319488000200 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo) = N3.frac (-2240173798971361531958121821841) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-18615004193712987788447709375 : Int) * 500638557967191863340050677760 + (-224017379897463229581393558207 : Int) * 12515963949179796583501266944) * (500638557967191863340050677760 : Int) = (-968617547645982741119301933207 : Int) * 12515963949179796583501266944 * 500638557967191863340050677760 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)) = N3.frac (-968617547645982741119301933207) (500638557967191863340050677760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-4653751048084555904336484375 : Int) * 5006385579671918633400506777600 + (-2240173798971361531958121821841 : Int) * 3128990987294949145875316736) * (5006385579671918633400506777600 : Int) = (-9686175475906650978896496821841 : Int) * 3128990987294949145875316736 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)) = N3.frac (-9686175475906650978896496821841) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G014082F03.g.lo = N3.frac (1888870552807) (549755813888) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G014082F03.g.hi = N3.frac (3777741105621) (1099511627776) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G014082F03.l.lo = N3.frac (3240367669701) (2199023255552) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G014082F03.l.hi = N3.frac (3240367669703) (2199023255552) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G014082F03.a.lo = N3.frac (1450315224741) (1099511627776) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G014082F03.a.hi = N3.frac (1450315224743) (1099511627776) := by simp only [q11EdgeS005G014082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G014082FE.getD 3 dflt).g.lo = q11EdgeS005G014082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G014082FE.getD 3 dflt).g.lo = N3.frac (1888870552807) (549755813888) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G014082FE.getD 3 dflt).g.hi = q11EdgeS005G014082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G014082FE.getD 3 dflt).g.hi = N3.frac (3777741105621) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G014082FE.getD 3 dflt).l.lo = q11EdgeS005G014082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G014082FE.getD 3 dflt).l.lo = N3.frac (3240367669701) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G014082FE.getD 3 dflt).l.hi = q11EdgeS005G014082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G014082FE.getD 3 dflt).l.hi = N3.frac (3240367669703) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G014082FE.getD 3 dflt).a.lo = q11EdgeS005G014082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G014082FE.getD 3 dflt).a.lo = N3.frac (1450315224741) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G014082FE.getD 3 dflt).a.hi = q11EdgeS005G014082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G014082FE.getD 3 dflt).a.hi = N3.frac (1450315224743) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-55266901350825000 : Int) * (3240367669703 : Int) * (12515963949179796583501266944 : Int) = (-22385635042734798515819371875 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) = N3.frac (-22385635042734798515819371875) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-55266901350825000 : Int) * (3240367669701 : Int) * (12515963949179796583501266944 : Int) = (-22385635042720981790481665625 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) = N3.frac (-22385635042720981790481665625) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (588986538784931603929471385600 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-3270763855813760229 : Int) * (1450315224743 : Int) * (588986538784931603929471385600 : Int) = (-279037565683871465510238243891 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi) = N3.frac (-279037565683871465510238243891) (588986538784931603929471385600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-3270763855813760229 : Int) * (1450315224741 : Int) * (10012771159343837266801013555200 : Int) = (-4743638616619273385962422625689 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo) = N3.frac (-4743638616619273385962422625689) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (588986538784931603929471385600 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-22385635042734798515819371875 : Int) * 588986538784931603929471385600 + (-279037565683871465510238243891 : Int) * 12515963949179796583501266944) * (10012771159343837266801013555200 : Int) = (-22652146650813653726329547646147 : Int) * 12515963949179796583501266944 * 588986538784931603929471385600 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)) = N3.frac (-22652146650813653726329547646147) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-22385635042720981790481665625 : Int) * 10012771159343837266801013555200 + (-4743638616619273385962422625689 : Int) * 12515963949179796583501266944) * (10012771159343837266801013555200 : Int) = (-22652146650796058818347755125689 : Int) * 12515963949179796583501266944 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)) = N3.frac (-22652146650796058818347755125689) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G014082F04.g.lo = N3.frac (5512212557061) (1099511627776) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G014082F04.g.hi = N3.frac (2756106278535) (549755813888) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G014082F04.l.lo = N3.frac (1841722123127) (1099511627776) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G014082F04.l.hi = N3.frac (230215265391) (137438953472) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G014082F04.a.lo = N3.frac (1501631804931) (1099511627776) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G014082F04.a.hi = N3.frac (1501631804933) (1099511627776) := by simp only [q11EdgeS005G014082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G014082FE.getD 4 dflt).g.lo = q11EdgeS005G014082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G014082FE.getD 4 dflt).g.lo = N3.frac (5512212557061) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G014082FE.getD 4 dflt).g.hi = q11EdgeS005G014082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G014082FE.getD 4 dflt).g.hi = N3.frac (2756106278535) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G014082FE.getD 4 dflt).l.lo = q11EdgeS005G014082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G014082FE.getD 4 dflt).l.lo = N3.frac (1841722123127) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G014082FE.getD 4 dflt).l.hi = q11EdgeS005G014082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G014082FE.getD 4 dflt).l.hi = N3.frac (230215265391) (137438953472) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G014082FE.getD 4 dflt).a.lo = q11EdgeS005G014082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G014082FE.getD 4 dflt).a.lo = N3.frac (1501631804931) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G014082FE.getD 4 dflt).a.hi = q11EdgeS005G014082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G014082FE.getD 4 dflt).a.hi = N3.frac (1501631804933) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-55266901350825000 : Int) * (230215265391 : Int) * (782247746823737286468829184 : Int) = (-1590410545227299221474696875 : Int) * 45532811597440001 * 137438953472 := by decide +kernel
  have hBridge671 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.hi) = N3.frac (-1590410545227299221474696875) (782247746823737286468829184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-55266901350825000 : Int) * (1841722123127 : Int) * (6257981974589898291750633472 : Int) = (-12723284361811485409128721875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.lo) = N3.frac (-12723284361811485409128721875) (6257981974589898291750633472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-3270763855813760229 : Int) * (1501631804933 : Int) * (10012771159343837266801013555200 : Int) = (-4911483032315235338170961409657 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.hi) = N3.frac (-4911483032315235338170961409657) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (588986538784931603929471385600 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-3270763855813760229 : Int) * (1501631804931 : Int) * (588986538784931603929471385600 : Int) = (-288910766606393753556431405247 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.lo) = N3.frac (-288910766606393753556431405247) (588986538784931603929471385600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (782247746823737286468829184 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-1590410545227299221474696875 : Int) * 10012771159343837266801013555200 + (-4911483032315235338170961409657 : Int) * 782247746823737286468829184) * (10012771159343837266801013555200 : Int) = (-25268738011224665373047081409657 : Int) * 782247746823737286468829184 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.hi)) = N3.frac (-25268738011224665373047081409657) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (588986538784931603929471385600 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-12723284361811485409128721875 : Int) * 588986538784931603929471385600 + (-288910766606393753556431405247 : Int) * 6257981974589898291750633472) * (10012771159343837266801013555200 : Int) = (-25268738011207070465065288889199 : Int) * 6257981974589898291750633472 * 588986538784931603929471385600 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.lo)) = N3.frac (-25268738011207070465065288889199) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G014082E0.g.lo = N3.frac (59904039637) (549755813888) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G014082E0.g.hi = N3.frac (59904039639) (549755813888) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G014082E0.l.lo = N3.frac (295174826259) (1099511627776) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G014082E0.l.hi = N3.frac (590349652521) (2199023255552) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G014082E0.a.lo = N3.frac (648134319139) (1099511627776) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G014082E0.a.hi = N3.frac (648134319141) (1099511627776) := by simp only [q11EdgeS005G014082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-55266901350825000 : Int) * (590349652521 : Int) * (12515963949179796583501266944 : Int) = (-4078349501046490533334978125 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) = N3.frac (-4078349501046490533334978125) (12515963949179796583501266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-55266901350825000 : Int) * (295174826259 : Int) * (6257981974589898291750633472 : Int) = (-2039174750512882722664209375 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge712 : (q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) = N3.frac (-2039174750512882722664209375) (6257981974589898291750633472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-3270763855813760229 : Int) * (648134319141 : Int) * (10012771159343837266801013555200 : Int) = (-2119894304758843380521939243289 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi) = N3.frac (-2119894304758843380521939243289) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-3270763855813760229 : Int) * (648134319139 : Int) * (10012771159343837266801013555200 : Int) = (-2119894304752301852810311722831 : Int) * 9106562319488000200 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo) = N3.frac (-2119894304752301852810311722831) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (12515963949179796583501266944 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-4078349501046490533334978125 : Int) * 10012771159343837266801013555200 + (-2119894304758843380521939243289 : Int) * 12515963949179796583501266944) * (10012771159343837266801013555200 : Int) = (-5382573905596035807189921743289 : Int) * 12515963949179796583501266944 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)) = N3.frac (-5382573905596035807189921743289) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (6257981974589898291750633472 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-2039174750512882722664209375 : Int) * 10012771159343837266801013555200 + (-2119894304752301852810311722831 : Int) * 6257981974589898291750633472) * (10012771159343837266801013555200 : Int) = (-5382573905572914209073046722831 : Int) * 6257981974589898291750633472 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)) = N3.frac (-5382573905572914209073046722831) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G014082E2.g.lo = N3.frac (-354229665765) (1099511627776) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G014082E2.g.hi = N3.frac (-88557416327) (274877906944) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G014082E2.l.lo = N3.frac (1132960511507) (2199023255552) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G014082E2.l.hi = N3.frac (283240128055) (549755813888) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G014082E2.a.lo = N3.frac (-237468962625) (274877906944) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G014082E2.a.hi = N3.frac (-474937925249) (549755813888) := by simp only [q11EdgeS005G014082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-55266901350825000 : Int) * (283240128055 : Int) * (3128990987294949145875316736 : Int) = (-1956725526976340684986921875 : Int) * 45532811597440001 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.hi) = N3.frac (-1956725526976340684986921875) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (736233173481164504911839232 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-55266901350825000 : Int) * (1132960511507 : Int) * (736233173481164504911839232 : Int) = (-460406006057629421003259375 : Int) * 45532811597440001 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.lo) = N3.frac (-460406006057629421003259375) (736233173481164504911839232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-3270763855813760229 : Int) * (-474937925249 : Int) * (5006385579671918633400506777600 : Int) = (1553409799659606669706411122021 : Int) * 9106562319488000200 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.hi) = N3.frac (1553409799659606669706411122021) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (9106562319488000200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (100127711593438372668010135552 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-3270763855813760229 : Int) * (-237468962625 : Int) * (100127711593438372668010135552 : Int) = (31068195993257548671244497645 : Int) * 9106562319488000200 * 274877906944 := by decide +kernel
  have hBridge758 : (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.lo) = N3.frac (31068195993257548671244497645) (100127711593438372668010135552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-1956725526976340684986921875 : Int) * 5006385579671918633400506777600 + (1553409799659606669706411122021 : Int) * 3128990987294949145875316736) * (5006385579671918633400506777600 : Int) = (-1577351043502538426272663877979 : Int) * 3128990987294949145875316736 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.hi)) = N3.frac (-1577351043502538426272663877979) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (736233173481164504911839232 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (100127711593438372668010135552 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (100127711593438372668010135552 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-460406006057629421003259375 : Int) * 100127711593438372668010135552 + (31068195993257548671244497645 : Int) * 736233173481164504911839232) * (100127711593438372668010135552 : Int) = (-31547020830580052585198777355 : Int) * 736233173481164504911839232 * 100127711593438372668010135552 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.lo)) = N3.frac (-31547020830580052585198777355) (100127711593438372668010135552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (2002554231868767453360202711040 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-1786824575092399505126913461661 : Int) * 2002554231868767453360202711040 - (-549748144253448499962559697943 : Int) * 5006385579671918633400506777600) * (10012771159343837266801013555200 : Int) = (-824908428917556510441028433607 : Int) * 5006385579671918633400506777600 * 2002554231868767453360202711040 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))) = N3.frac (-824908428917556510441028433607) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (625798197458989829175063347200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-223353071688561920329688087679 : Int) * 10012771159343837266801013555200 - (-2748740721384317830226076010173 : Int) * 625798197458989829175063347200) * (10012771159343837266801013555200 : Int) = (-824908425632672895048933392691 : Int) * 625798197458989829175063347200 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))) = N3.frac (-824908425632672895048933392691) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-824908428917556510441028433607 : Int) * (312899098729494914587531673600000000000000 : Int) = (-1924786334140965191029066345083 : Int) * 93750000000 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)))) = N3.frac (-1924786334140965191029066345083) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-824908425632672895048933392691 : Int) * (312899098729494914587531673600000000000000 : Int) = (-1924786326476236755114177916279 : Int) * 93750000000 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)))) = N3.frac (-1924786326476236755114177916279) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 312899098729494914587531673600000000000000 + (-1924786334140965191029066345083 : Int) * 1) * (312899098729494914587531673600000000000000 : Int) = (-1924786334140965191029066345083 : Int) * 1 * 312899098729494914587531673600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) = N3.frac (-1924786334140965191029066345083) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 312899098729494914587531673600000000000000 + (-1924786326476236755114177916279 : Int) * 1) * (312899098729494914587531673600000000000000 : Int) = (-1924786326476236755114177916279 : Int) * 1 * 312899098729494914587531673600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) = N3.frac (-1924786326476236755114177916279) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-2748740721384317830226076010173 : Int) * 10012771159343837266801013555200 - (-2016370284789856387072936613793 : Int) * 10012771159343837266801013555200) * (500638557967191863340050677760 : Int) = (-36618521829723072157656969819 : Int) * 10012771159343837266801013555200 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))) = N3.frac (-36618521829723072157656969819) (500638557967191863340050677760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (2002554231868767453360202711040 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-549748144253448499962559697943 : Int) * 10012771159343837266801013555200 - (-2016370284812977985189811634251 : Int) * 2002554231868767453360202711040) * (1251596394917979658350126694400 : Int) = (-91546304556783064327873356933 : Int) * 2002554231868767453360202711040 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))) = N3.frac (-91546304556783064327873356933) (1251596394917979658350126694400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-36618521829723072157656969819 : Int) * (1 : Int) = (0 : Int) * 1 * 500638557967191863340050677760 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-91546304556783064327873356933 : Int) * (1 : Int) = (0 : Int) * 1 * 1251596394917979658350126694400 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-1924786334140965191029066345083 : Int) * 1 + (0 : Int) * 312899098729494914587531673600000000000000) * (312899098729494914587531673600000000000000 : Int) = (-1924786334140965191029066345083 : Int) * 312899098729494914587531673600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) = N3.frac (-1924786334140965191029066345083) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-1924786326476236755114177916279 : Int) * 1 + (0 : Int) * 312899098729494914587531673600000000000000) * (312899098729494914587531673600000000000000 : Int) = (-1924786326476236755114177916279 : Int) * 312899098729494914587531673600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) = N3.frac (-1924786326476236755114177916279) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-2016370284812977985189811634251 : Int) * 10012771159343837266801013555200 - (-1406375541457696822737823548111 : Int) * 10012771159343837266801013555200) * (500638557967191863340050677760 : Int) = (-30499737167764058122599404307 : Int) * 10012771159343837266801013555200 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))) = N3.frac (-30499737167764058122599404307) (500638557967191863340050677760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-2016370284789856387072936613793 : Int) * 10012771159343837266801013555200 - (-1406375541475291730719616068569 : Int) * 10012771159343837266801013555200) * (1251596394917979658350126694400 : Int) = (-76249342914320582044165068153 : Int) * 10012771159343837266801013555200 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))) = N3.frac (-76249342914320582044165068153) (1251596394917979658350126694400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (2503192789835959316700253388800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-30499737167764058122599404307 : Int) * (2503192789835959316700253388800000000000 : Int) = (-43798702802433616275541978103020610557 : Int) * 15000000000 * 500638557967191863340050677760 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)))) = N3.frac (-43798702802433616275541978103020610557) (2503192789835959316700253388800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (6257981974589898291750633472000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-76249342914320582044165068153 : Int) * (6257981974589898291750633472000000000000 : Int) = (-109496756998775247583689017424703486903 : Int) * 15000000000 * 1251596394917979658350126694400 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)))) = N3.frac (-109496756998775247583689017424703486903) (6257981974589898291750633472000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (2503192789835959316700253388800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (78224774682373728646882918400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-1924786334140965191029066345083 : Int) * 2503192789835959316700253388800000000000 + (-43798702802433616275541978103020610557 : Int) * 312899098729494914587531673600000000000000) * (78224774682373728646882918400000000000000 : Int) = (-1368709463057247092145928113476660666177 : Int) * 312899098729494914587531673600000000000000 * 2503192789835959316700253388800000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) = N3.frac (-1368709463057247092145928113476660666177) (78224774682373728646882918400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (6257981974589898291750633472000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-1924786326476236755114177916279 : Int) * 6257981974589898291750633472000000000000 + (-109496756998775247583689017424703486903 : Int) * 312899098729494914587531673600000000000000) * (312899098729494914587531673600000000000000 : Int) = (-5474837851863548705660687626349352261429 : Int) * 312899098729494914587531673600000000000000 * 6257981974589898291750633472000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) = N3.frac (-5474837851863548705660687626349352261429) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (588986538784931603929471385600 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-1406375541475291730719616068569 : Int) * 588986538784931603929471385600 - (-55483323490335463717507946397 : Int) * 10012771159343837266801013555200) * (500638557967191863340050677760 : Int) = (-23157952106979442376099048991 : Int) * 10012771159343837266801013555200 * 588986538784931603929471385600 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))) = N3.frac (-23157952106979442376099048991) (500638557967191863340050677760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-1406375541457696822737823548111 : Int) * 10012771159343837266801013555200 - (-943216499353297791179427609207 : Int) * 10012771159343837266801013555200) * (1251596394917979658350126694400 : Int) = (-57894880263049878944799492363 : Int) * 10012771159343837266801013555200 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))) = N3.frac (-57894880263049878944799492363) (1251596394917979658350126694400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (62579819745898982917506334720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-23157952106979442376099048991 : Int) * (62579819745898982917506334720000000000000 : Int) = (-1597428855494119275234988171125836903413 : Int) * 375000000000 * 500638557967191863340050677760 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)))) = N3.frac (-1597428855494119275234988171125836903413) (62579819745898982917506334720000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-57894880263049878944799492363 : Int) * (156449549364747457293765836800000000000000 : Int) = (-3993572138431875268931675571679255034009 : Int) * 375000000000 * 1251596394917979658350126694400 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)))) = N3.frac (-3993572138431875268931675571679255034009) (156449549364747457293765836800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (78224774682373728646882918400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (62579819745898982917506334720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-1368709463057247092145928113476660666177 : Int) * 62579819745898982917506334720000000000000 + (-1597428855494119275234988171125836903413 : Int) * 78224774682373728646882918400000000000000) * (312899098729494914587531673600000000000000 : Int) = (-13461982129699584744758653309535827181773 : Int) * 78224774682373728646882918400000000000000 * 62579819745898982917506334720000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) = N3.frac (-13461982129699584744758653309535827181773) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-5474837851863548705660687626349352261429 : Int) * 156449549364747457293765836800000000000000 + (-3993572138431875268931675571679255034009 : Int) * 312899098729494914587531673600000000000000) * (312899098729494914587531673600000000000000 : Int) = (-13461982128727299243524038769707862329447 : Int) * 312899098729494914587531673600000000000000 * 156449549364747457293765836800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) = N3.frac (-13461982128727299243524038769707862329447) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-943216499353297791179427609207 : Int) * 1001277115934383726680101355520 - (-64142200119152982862533362109 : Int) * 10012771159343837266801013555200) * (10012771159343837266801013555200 : Int) = (-301794498161767962554093988117 : Int) * 10012771159343837266801013555200 * 1001277115934383726680101355520 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))) = N3.frac (-301794498161767962554093988117) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (588986538784931603929471385600 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-55483323490335463717507946397 : Int) * 2503192789835959316700253388800 - (-160355500302281184151781535387 : Int) * 588986538784931603929471385600) * (10012771159343837266801013555200 : Int) = (-301794498126578146590508947201 : Int) * 588986538784931603929471385600 * 2503192789835959316700253388800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))) = N3.frac (-301794498126578146590508947201) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (25031927898359593167002533888000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-301794498161767962554093988117 : Int) * (25031927898359593167002533888000000000000 : Int) = (-524829066151761949595128327861356921643 : Int) * 7500000000 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)))) = N3.frac (-524829066151761949595128327861356921643) (25031927898359593167002533888000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (25031927898359593167002533888000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-301794498126578146590508947201 : Int) * (25031927898359593167002533888000000000000 : Int) = (-524829066090565876231586962015407830079 : Int) * 7500000000 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)))) = N3.frac (-524829066090565876231586962015407830079) (25031927898359593167002533888000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (25031927898359593167002533888000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-13461982129699584744758653309535827181773 : Int) * 25031927898359593167002533888000000000000 + (-524829066151761949595128327861356921643 : Int) * 312899098729494914587531673600000000000000) * (625798197458989829175063347200000000000000 : Int) = (-40044690913193218229395514815605577404621 : Int) * 312899098729494914587531673600000000000000 * 25031927898359593167002533888000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))))) = N3.frac (-40044690913193218229395514815605577404621) (625798197458989829175063347200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (25031927898359593167002533888000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-13461982128727299243524038769707862329447 : Int) * 25031927898359593167002533888000000000000 + (-524829066090565876231586962015407830079 : Int) * 312899098729494914587531673600000000000000) * (625798197458989829175063347200000000000000 : Int) = (-40044690909718745392837751589800920410869 : Int) * 312899098729494914587531673600000000000000 * 25031927898359593167002533888000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))))) = N3.frac (-40044690909718745392837751589800920410869) (625798197458989829175063347200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (200255423186876745336020271104 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-160355500302281184151781535387 : Int) * 5006385579671918633400506777600 - (-251536323997215063289506010599 : Int) * 2503192789835959316700253388800) * (200255423186876745336020271104 : Int) = (-2766987064293892200562282407 : Int) * 2503192789835959316700253388800 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo))) = N3.frac (-2766987064293892200562282407) (200255423186876745336020271104) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-64142200119152982862533362109 : Int) * 1251596394917979658350126694400 - (-62884081003575638120756505207 : Int) * 1001277115934383726680101355520) * (5006385579671918633400506777600 : Int) = (-69174676581462361829640789717 : Int) * 1001277115934383726680101355520 * 1251596394917979658350126694400 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi))) = N3.frac (-69174676581462361829640789717) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (200255423186876745336020271104 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (6257981974589898291750633472000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-2766987064293892200562282407 : Int) * (6257981974589898291750633472000000000000 : Int) = (-74168812971777082858168243378345755039 : Int) * 93750000000 * 200255423186876745336020271104 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)))) = N3.frac (-74168812971777082858168243378345755039) (6257981974589898291750633472000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-69174676581462361829640789717 : Int) * (156449549364747457293765836800000000000000 : Int) = (-1854220323600583744680297058011896318909 : Int) * 93750000000 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)))) = N3.frac (-1854220323600583744680297058011896318909) (156449549364747457293765836800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (6257981974589898291750633472000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-40044690913193218229395514815605577404621 : Int) * 6257981974589898291750633472000000000000 + (-74168812971777082858168243378345755039 : Int) * 625798197458989829175063347200000000000000) * (625798197458989829175063347200000000000000 : Int) = (-47461572210370926515212339153440152908521 : Int) * 625798197458989829175063347200000000000000 * 6257981974589898291750633472000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo))))) = N3.frac (-47461572210370926515212339153440152908521) (625798197458989829175063347200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (125159639491797965835012669440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-40044690909718745392837751589800920410869 : Int) * 156449549364747457293765836800000000000000 + (-1854220323600583744680297058011896318909 : Int) * 625798197458989829175063347200000000000000) * (125159639491797965835012669440000000000000 : Int) = (-9492314440824216074311787964369701137301 : Int) * 625798197458989829175063347200000000000000 * 156449549364747457293765836800000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi))))) = N3.frac (-9492314440824216074311787964369701137301) (125159639491797965835012669440000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-62884081003575638120756505207 : Int) * 10012771159343837266801013555200 - (-518311895240180316651593986917 : Int) * 1251596394917979658350126694400) * (10012771159343837266801013555200 : Int) = (15239247211575211685541945261 : Int) * 1251596394917979658350126694400 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo))) = N3.frac (15239247211575211685541945261) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-251536323997215063289506010599 : Int) * 2503192789835959316700253388800 - (-129577978208980154512887566901 : Int) * 5006385579671918633400506777600) * (5006385579671918633400506777600 : Int) = (7619632420745245736269123203 : Int) * 5006385579671918633400506777600 * 2503192789835959316700253388800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi))) = N3.frac (7619632420745245736269123203) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (15239247211575211685541945261 : Int) * (312899098729494914587531673600000000000000 : Int) = (476226475356645616102660718844402684913 : Int) * 93750000000 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)))) = N3.frac (476226475356645616102660718844402684913) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (7619632420745245736269123203 : Int) * (156449549364747457293765836800000000000000 : Int) = (238113513145749051784828351514993625599 : Int) * 93750000000 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)))) = N3.frac (238113513145749051784828351514993625599) (156449549364747457293765836800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (125159639491797965835012669440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-47461572210370926515212339153440152908521 : Int) * 312899098729494914587531673600000000000000 + (476226475356645616102660718844402684913 : Int) * 625798197458989829175063347200000000000000) * (125159639491797965835012669440000000000000 : Int) = (-9301823851931527056601403543150269507739 : Int) * 625798197458989829175063347200000000000000 * 312899098729494914587531673600000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo))))) = N3.frac (-9301823851931527056601403543150269507739) (125159639491797965835012669440000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (125159639491797965835012669440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-9492314440824216074311787964369701137301 : Int) * 156449549364747457293765836800000000000000 + (238113513145749051784828351514993625599 : Int) * 125159639491797965835012669440000000000000) * (625798197458989829175063347200000000000000 : Int) = (-46509118151538084164419626415788531184109 : Int) * 125159639491797965835012669440000000000000 * 156449549364747457293765836800000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi))))) = N3.frac (-46509118151538084164419626415788531184109) (625798197458989829175063347200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-129577978208980154512887566901 : Int) * 2503192789835959316700253388800 - (-167110531187671069648165533063 : Int) * 2503192789835959316700253388800) * (1251596394917979658350126694400 : Int) = (18766276489345457567638983081 : Int) * 2503192789835959316700253388800 * 2503192789835959316700253388800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))) = N3.frac (18766276489345457567638983081) (1251596394917979658350126694400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-518311895240180316651593986917 : Int) * 1001277115934383726680101355520 - (-66844212569676312926831465271 : Int) * 10012771159343837266801013555200) * (10012771159343837266801013555200 : Int) = (150130230456582812616720665793 : Int) * 10012771159343837266801013555200 * 1001277115934383726680101355520 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))) = N3.frac (150130230456582812616720665793) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (1251596394917979658350126694400 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (39112387341186864323441459200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (18766276489345457567638983081 : Int) * (39112387341186864323441459200000000000000 : Int) = (586446140285790123492269735425370338973 : Int) * 93750000000 * 1251596394917979658350126694400 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo)))) = N3.frac (586446140285790123492269735425370338973) (39112387341186864323441459200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (150130230456582812616720665793 : Int) * (312899098729494914587531673600000000000000 : Int) = (4691569701718169484120326535159009778069 : Int) * 93750000000 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi)))) = N3.frac (4691569701718169484120326535159009778069) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (125159639491797965835012669440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (39112387341186864323441459200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-9301823851931527056601403543150269507739 : Int) * 39112387341186864323441459200000000000000 + (586446140285790123492269735425370338973 : Int) * 125159639491797965835012669440000000000000) * (625798197458989829175063347200000000000000 : Int) = (-37125981015084993307130701948945422115127 : Int) * 125159639491797965835012669440000000000000 * 39112387341186864323441459200000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))))) = N3.frac (-37125981015084993307130701948945422115127) (625798197458989829175063347200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (36811658674058225245591961600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-46509118151538084164419626415788531184109 : Int) * 312899098729494914587531673600000000000000 + (4691569701718169484120326535159009778069 : Int) * 625798197458989829175063347200000000000000) * (36811658674058225245591961600000000000000 : Int) = (-2183881102829514423304645490910030095763 : Int) * 625798197458989829175063347200000000000000 * 312899098729494914587531673600000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))))) = N3.frac (-2183881102829514423304645490910030095763) (36811658674058225245591961600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-7522959334948496439660846183489 : Int) * 5006385579671918633400506777600 - (-4524936520755190882377692391111 : Int) * 5006385579671918633400506777600) * (2503192789835959316700253388800 : Int) = (-1499011407096652778641576896189 : Int) * 5006385579671918633400506777600 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo))) = N3.frac (-1499011407096652778641576896189) (2503192789835959316700253388800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (62579819745898982917506334720 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-376147966744774273229464496163 : Int) * 250319278983595931670025338880 - (-226246826441647796679451932567 : Int) * 250319278983595931670025338880) * (62579819745898982917506334720 : Int) = (-37475285075781619137503140899 : Int) * 250319278983595931670025338880 * 250319278983595931670025338880 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi))) = N3.frac (-37475285075781619137503140899) (62579819745898982917506334720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-1499011407096652778641576896189 : Int) * (156449549364747457293765836800000000000000 : Int) = (-72906488815126842274551733690764530781833 : Int) * 187500000000 * 2503192789835959316700253388800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)))) = N3.frac (-72906488815126842274551733690764530781833) (156449549364747457293765836800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (62579819745898982917506334720 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (3911238734118686432344145920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-37475285075781619137503140899 : Int) * (3911238734118686432344145920000000000000 : Int) = (-1822662215435027123701295257878967103703 : Int) * 187500000000 * 62579819745898982917506334720 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)))) = N3.frac (-1822662215435027123701295257878967103703) (3911238734118686432344145920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 156449549364747457293765836800000000000000 + (-72906488815126842274551733690764530781833 : Int) * 1) * (156449549364747457293765836800000000000000 : Int) = (-72906488815126842274551733690764530781833 : Int) * 1 * 156449549364747457293765836800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo))))) = N3.frac (-72906488815126842274551733690764530781833) (156449549364747457293765836800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (3911238734118686432344145920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (3911238734118686432344145920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 3911238734118686432344145920000000000000 + (-1822662215435027123701295257878967103703 : Int) * 1) * (3911238734118686432344145920000000000000 : Int) = (-1822662215435027123701295257878967103703 : Int) * 1 * 3911238734118686432344145920000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi))))) = N3.frac (-1822662215435027123701295257878967103703) (3911238734118686432344145920000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-968617547645982741119301933207 : Int) * 250319278983595931670025338880 - (-376147966744774273229464496163 : Int) * 500638557967191863340050677760) * (500638557967191863340050677760 : Int) = (-216321614156434194660372940881 : Int) * 500638557967191863340050677760 * 250319278983595931670025338880 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo))) = N3.frac (-216321614156434194660372940881) (500638557967191863340050677760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (312899098729494914587531673600 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-9686175475906650978896496821841 : Int) * 5006385579671918633400506777600 - (-7522959334948496439660846183489 : Int) * 5006385579671918633400506777600) * (312899098729494914587531673600 : Int) = (-135201008809884658702228164897 : Int) * 5006385579671918633400506777600 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi))) = N3.frac (-135201008809884658702228164897) (312899098729494914587531673600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (50063855796719186334005067776000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-216321614156434194660372940881 : Int) * (50063855796719186334005067776000000000000 : Int) = (-4701957056940311994851325332347929826287 : Int) * 300000000000 * 500638557967191863340050677760 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)))) = N3.frac (-4701957056940311994851325332347929826287) (50063855796719186334005067776000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (312899098729494914587531673600 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (31289909872949491458753167360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-135201008809884658702228164897 : Int) * (31289909872949491458753167360000000000000 : Int) = (-2938723159764191076179424495417402834719 : Int) * 300000000000 * 312899098729494914587531673600 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)))) = N3.frac (-2938723159764191076179424495417402834719) (31289909872949491458753167360000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (156449549364747457293765836800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (50063855796719186334005067776000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (1251596394917979658350126694400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-72906488815126842274551733690764530781833 : Int) * 50063855796719186334005067776000000000000 + (-4701957056940311994851325332347929826287 : Int) * 156449549364747457293765836800000000000000) * (1251596394917979658350126694400000000000000 : Int) = (-700800836944522538067697002834814491911839 : Int) * 156449549364747457293765836800000000000000 * 50063855796719186334005067776000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo))))) = N3.frac (-700800836944522538067697002834814491911839) (1251596394917979658350126694400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (3911238734118686432344145920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (31289909872949491458753167360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (31289909872949491458753167360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-1822662215435027123701295257878967103703 : Int) * 31289909872949491458753167360000000000000 + (-2938723159764191076179424495417402834719 : Int) * 3911238734118686432344145920000000000000) * (31289909872949491458753167360000000000000 : Int) = (-17520020883244408065789786558449139664343 : Int) * 3911238734118686432344145920000000000000 * 31289909872949491458753167360000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi))))) = N3.frac (-17520020883244408065789786558449139664343) (31289909872949491458753167360000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (2002554231868767453360202711040 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-22652146650813653726329547646147 : Int) * 5006385579671918633400506777600 - (-9686175475906650978896496821841 : Int) * 10012771159343837266801013555200) * (2002554231868767453360202711040 : Int) = (-655959139800070353707310800493 : Int) * 10012771159343837266801013555200 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo))) = N3.frac (-655959139800070353707310800493) (2002554231868767453360202711040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (500638557967191863340050677760 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-22652146650796058818347755125689 : Int) * 500638557967191863340050677760 - (-968617547645982741119301933207 : Int) * 10012771159343837266801013555200) * (10012771159343837266801013555200 : Int) = (-3279795697876403995961716461549 : Int) * 10012771159343837266801013555200 * 500638557967191863340050677760 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi))) = N3.frac (-3279795697876403995961716461549) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (2002554231868767453360202711040 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (1001277115934383726680101355520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-655959139800070353707310800493 : Int) * (1001277115934383726680101355520000000000000 : Int) = (-1462250069701174573177994009227446244377 : Int) * 500000000000 * 2002554231868767453360202711040 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)))) = N3.frac (-1462250069701174573177994009227446244377) (1001277115934383726680101355520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-3279795697876403995961716461549 : Int) * (5006385579671918633400506777600000000000000 : Int) = (-7311250346000392556111900799773872574361 : Int) * 500000000000 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)))) = N3.frac (-7311250346000392556111900799773872574361) (5006385579671918633400506777600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (1251596394917979658350126694400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (1001277115934383726680101355520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-700800836944522538067697002834814491911839 : Int) * 1001277115934383726680101355520000000000000 + (-1462250069701174573177994009227446244377 : Int) * 1251596394917979658350126694400000000000000) * (5006385579671918633400506777600000000000000 : Int) = (-2810514598126596025136677981385395198869241 : Int) * 1251596394917979658350126694400000000000000 * 1001277115934383726680101355520000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo))))) = N3.frac (-2810514598126596025136677981385395198869241) (5006385579671918633400506777600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (31289909872949491458753167360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-17520020883244408065789786558449139664343 : Int) * 5006385579671918633400506777600000000000000 + (-7311250346000392556111900799773872574361 : Int) * 31289909872949491458753167360000000000000) * (5006385579671918633400506777600000000000000 : Int) = (-2810514591665105683082477750151636218869241 : Int) * 31289909872949491458753167360000000000000 * 5006385579671918633400506777600000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi))))) = N3.frac (-2810514591665105683082477750151636218869241) (5006385579671918633400506777600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (156449549364747457293765836800 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-25268738011224665373047081409657 : Int) * 10012771159343837266801013555200 - (-22652146650796058818347755125689 : Int) * 10012771159343837266801013555200) * (156449549364747457293765836800 : Int) = (-40884240006696977417176973187 : Int) * 10012771159343837266801013555200 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo))) = N3.frac (-40884240006696977417176973187) (156449549364747457293765836800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-25268738011207070465065288889199 : Int) * 10012771159343837266801013555200 - (-22652146650813653726329547646147 : Int) * 10012771159343837266801013555200) * (2503192789835959316700253388800 : Int) = (-654147840098354184683935310763 : Int) * 10012771159343837266801013555200 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi))) = N3.frac (-654147840098354184683935310763) (2503192789835959316700253388800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (156449549364747457293765836800 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-40884240006696977417176973187 : Int) * (1 : Int) = (0 : Int) * 1 * 156449549364747457293765836800 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-654147840098354184683935310763 : Int) * (1 : Int) = (0 : Int) * 1 * 2503192789835959316700253388800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-2810514598126596025136677981385395198869241 : Int) * 1 + (0 : Int) * 5006385579671918633400506777600000000000000) * (5006385579671918633400506777600000000000000 : Int) = (-2810514598126596025136677981385395198869241 : Int) * 5006385579671918633400506777600000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo))))) = N3.frac (-2810514598126596025136677981385395198869241) (5006385579671918633400506777600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-2810514591665105683082477750151636218869241 : Int) * 1 + (0 : Int) * 5006385579671918633400506777600000000000000) * (5006385579671918633400506777600000000000000 : Int) = (-2810514591665105683082477750151636218869241 : Int) * 5006385579671918633400506777600000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi))))) = N3.frac (-2810514591665105683082477750151636218869241) (5006385579671918633400506777600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (2503192789835959316700253388800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-1786824575092399505126913461661 : Int) * 2503192789835959316700253388800 - (-167110531187671069648165533063 : Int) * 5006385579671918633400506777600) * (1001277115934383726680101355520 : Int) = (-290520702543411473166116479107 : Int) * 5006385579671918633400506777600 * 2503192789835959316700253388800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))) = N3.frac (-290520702543411473166116479107) (1001277115934383726680101355520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (625798197458989829175063347200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-223353071688561920329688087679 : Int) * 1001277115934383726680101355520 - (-66844212569676312926831465271 : Int) * 625798197458989829175063347200) * (5006385579671918633400506777600 : Int) = (-1452603510660113798003347375077 : Int) * 625798197458989829175063347200 * 1001277115934383726680101355520 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))) = N3.frac (-1452603510660113798003347375077) (5006385579671918633400506777600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (100127711593438372668010135552 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-5382573905596035807189921743289 : Int) * 100127711593438372668010135552 - (-31547020830580052585198777355 : Int) * 10012771159343837266801013555200) * (10012771159343837266801013555200 : Int) = (-2227871822538030548670044007789 : Int) * 10012771159343837266801013555200 * 100127711593438372668010135552 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.lo))) = N3.frac (-2227871822538030548670044007789) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-5382573905572914209073046722831 : Int) * 5006385579671918633400506777600 - (-1577351043502538426272663877979 : Int) * 10012771159343837266801013555200) * (10012771159343837266801013555200 : Int) = (-2227871818567837356527718966873 : Int) * 10012771159343837266801013555200 * 5006385579671918633400506777600 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.hi))) = N3.frac (-2227871818567837356527718966873) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (1001277115934383726680101355520 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-290520702543411473166116479107 : Int) * 10012771159343837266801013555200 + (-2227871822538030548670044007789 : Int) * 1001277115934383726680101355520) * (10012771159343837266801013555200 : Int) = (-5133078847972145280331208798859 : Int) * 1001277115934383726680101355520 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.lo)))) = N3.frac (-5133078847972145280331208798859) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-1452603510660113798003347375077 : Int) * 10012771159343837266801013555200 + (-2227871818567837356527718966873 : Int) * 5006385579671918633400506777600) * (10012771159343837266801013555200 : Int) = (-5133078839888064952534413717027 : Int) * 5006385579671918633400506777600 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.hi)))) = N3.frac (-5133078839888064952534413717027) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (119361533633993116221440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-55266901350825000 : Int) * (157148464642155793327314923 : Int) * (119361533633993116221440000000000000000 : Int) = (-347404347712465390579259225572755234459 : Int) * 45532811597440001 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G014082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-347404347712465390579259225572755234459) (119361533633993116221440000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (56170133474820289986560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-55266901350825000 : Int) * (1257187716482548928405104471 : Int) * (56170133474820289986560000000000000000 : Int) = (-163484398838376424679555822355612110679 : Int) * 45532811597440001 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G014082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-163484398838376424679555822355612110679) (56170133474820289986560000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (250319278983595931670025338880 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-226246826441647796679451932567 : Int) * 10012771159343837266801013555200 - (-5382573905572914209073046722831 : Int) * 250319278983595931670025338880) * (10012771159343837266801013555200 : Int) = (-3667299152092997658105030579849 : Int) * 250319278983595931670025338880 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo))) = N3.frac (-3667299152092997658105030579849) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (5006385579671918633400506777600 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-4524936520755190882377692391111 : Int) * 10012771159343837266801013555200 - (-5382573905596035807189921743289 : Int) * 5006385579671918633400506777600) * (10012771159343837266801013555200 : Int) = (-3667299135914345957565463038933 : Int) * 5006385579671918633400506777600 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi))) = N3.frac (-3667299135914345957565463038933) (10012771159343837266801013555200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (119361533633993116221440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (61113105220604475505377280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-347404347712465390579259225572755234459 : Int) * 10012771159343837266801013555200 + (-3667299152092997658105030579849 : Int) * 119361533633993116221440000000000000000) * (61113105220604475505377280000000000000000 : Int) = (-200254443705131142635913185528461861683633 : Int) * 119361533633993116221440000000000000000 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)))) = N3.frac (-200254443705131142635913185528461861683633) (61113105220604475505377280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (56170133474820289986560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (61113105220604475505377280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-163484398838376424679555822355612110679 : Int) * 10012771159343837266801013555200 + (-3667299135914345957565463038933 : Int) * 56170133474820289986560000000000000000) * (61113105220604475505377280000000000000000 : Int) = (-200254443513755759265013125341393525246877 : Int) * 56170133474820289986560000000000000000 * 10012771159343837266801013555200 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)))) = N3.frac (-200254443513755759265013125341393525246877) (61113105220604475505377280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (61113105220604475505377280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (61113105220604475505377280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-200254443705131142635913185528461861683633 : Int) * 1 + (0 : Int) * 61113105220604475505377280000000000000000) * (61113105220604475505377280000000000000000 : Int) = (-200254443705131142635913185528461861683633 : Int) * 61113105220604475505377280000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)))) + (0 : Rat)) = N3.frac (-200254443705131142635913185528461861683633) (61113105220604475505377280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (61113105220604475505377280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (61113105220604475505377280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-200254443513755759265013125341393525246877 : Int) * 1 + (0 : Int) * 61113105220604475505377280000000000000000) * (61113105220604475505377280000000000000000 : Int) = (-200254443513755759265013125341393525246877 : Int) * 61113105220604475505377280000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)))) + (0 : Rat)) = N3.frac (-200254443513755759265013125341393525246877) (61113105220604475505377280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (61113105220604475505377280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (30556552610302237752688640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-5133078847972145280331208798859 : Int) * 61113105220604475505377280000000000000000 - (-200254443513755759265013125341393525246877 : Int) * 10012771159343837266801013555200) * (30556552610302237752688640000000000000000 : Int) = (84462308280400385490870793631210068287501 : Int) * 10012771159343837266801013555200 * 61113105220604475505377280000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.lo)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)))) + (0 : Rat))) = N3.frac (84462308280400385490870793631210068287501) (30556552610302237752688640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (10012771159343837266801013555200 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (61113105220604475505377280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (30556552610302237752688640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-5133078839888064952534413717027 : Int) * 61113105220604475505377280000000000000000 - (-200254443705131142635913185528461861683633 : Int) * 10012771159343837266801013555200) * (30556552610302237752688640000000000000000 : Int) = (84462308400758732473552254028186619318379 : Int) * 10012771159343837266801013555200 * 61113105220604475505377280000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.hi)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)))) + (0 : Rat))) = N3.frac (84462308400758732473552254028186619318379) (30556552610302237752688640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (625798197458989829175063347200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-37125981015084993307130701948945422115127 : Int) * (312899098729494914587531673600000000000000 : Int) = (-37125981015084993307130701948945422115127 : Int) * 1 * 625798197458989829175063347200000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo)))))) = N3.frac (-37125981015084993307130701948945422115127) (312899098729494914587531673600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (36811658674058225245591961600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (18405829337029112622795980800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-2183881102829514423304645490910030095763 : Int) * (18405829337029112622795980800000000000000 : Int) = (-2183881102829514423304645490910030095763 : Int) * 1 * 36811658674058225245591961600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi)))))) = N3.frac (-2183881102829514423304645490910030095763) (18405829337029112622795980800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (30556552610302237752688640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (18405829337029112622795980800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (7822477468237372864688291840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((84462308280400385490870793631210068287501 : Int) * 18405829337029112622795980800000000000000 - (-2183881102829514423304645490910030095763 : Int) * 30556552610302237752688640000000000000000) * (7822477468237372864688291840000000000000000 : Int) = (22550500388485042315567397503226540272299531 : Int) * 30556552610302237752688640000000000000000 * 18405829337029112622795980800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.lo)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))))))) = N3.frac (22550500388485042315567397503226540272299531) (7822477468237372864688291840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (30556552610302237752688640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (312899098729494914587531673600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (7822477468237372864688291840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((84462308400758732473552254028186619318379 : Int) * 312899098729494914587531673600000000000000 - (-37125981015084993307130701948945422115127 : Int) * 30556552610302237752688640000000000000000) * (7822477468237372864688291840000000000000000 : Int) = (22550500475971360345907644579939410098383199 : Int) * 30556552610302237752688640000000000000000 * 312899098729494914587531673600000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.hi)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))))))) = N3.frac (22550500475971360345907644579939410098383199) (7822477468237372864688291840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (7822477468237372864688291840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((22550500388485042315567397503226540272299531 : Int) * 5006385579671918633400506777600000000000000 - (-2810514591665105683082477750151636218869241 : Int) * 7822477468237372864688291840000000000000000) * (125159639491797965835012669440000000000000000 : Int) = (431070871007388319126140303805415549828523521 : Int) * 7822477468237372864688291840000000000000000 * 5006385579671918633400506777600000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.lo)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)))))) = N3.frac (431070871007388319126140303805415549828523521) (125159639491797965835012669440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (7822477468237372864688291840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (5006385579671918633400506777600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((22550500475971360345907644579939410098383199 : Int) * 5006385579671918633400506777600000000000000 - (-2810514598126596025136677981385395198869241 : Int) * 7822477468237372864688291840000000000000000) * (125159639491797965835012669440000000000000000 : Int) = (431070872568706666162939262813665441545862209 : Int) * 7822477468237372864688291840000000000000000 * 5006385579671918633400506777600000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.hi)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)))))) = N3.frac (431070872568706666162939262813665441545862209) (125159639491797965835012669440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (26845783675 : Int) * (68719476736 : Int) = (26845783675 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G014082FS48.d.lo) = N3.frac (26845783675) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (107383135121 : Int) * (274877906944 : Int) = (107383135121 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G014082FS48.d.hi) = N3.frac (107383135121) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((431070871007388319126140303805415549828523521 : Int) * 274877906944 - (107383135121 : Int) * 125159639491797965835012669440000000000000000) * (125159639491797965835012669440000000000000000 : Int) = (382176310405318964275406552595415549828523521 : Int) * 125159639491797965835012669440000000000000000 * 274877906944 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.lo)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G014082FS48.d.hi)) = N3.frac (382176310405318964275406552595415549828523521) (125159639491797965835012669440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((431070872568706666162939262813665441545862209 : Int) * 68719476736 - (26845783675 : Int) * 125159639491797965835012669440000000000000000) * (125159639491797965835012669440000000000000000 : Int) = (382176312158330448137427915813665441545862209 : Int) * 125159639491797965835012669440000000000000000 * 68719476736 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.hi)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G014082FS48.d.lo)) = N3.frac (382176312158330448137427915813665441545862209) (125159639491797965835012669440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G014082D.lo = N3.frac (382176310405318964275406552595415549828523521) (125159639491797965835012669440000000000000000) := by simp only [q11EdgeS005G014082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G014082D.hi = N3.frac (382176312158330448137427915813665441545862209) (125159639491797965835012669440000000000000000) := by simp only [q11EdgeS005G014082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (382176310405318964275406552595415549828523521 : Int) * 125159639491797965835012669440000000000000000 = (382176310405318964275406552595415549828523521 : Int) * 125159639491797965835012669440000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.lo)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G014082FS48.d.hi)) = q11EdgeS005G014082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (125159639491797965835012669440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (382176312158330448137427915813665441545862209 : Int) * 125159639491797965835012669440000000000000000 = (382176312158330448137427915813665441545862209 : Int) * 125159639491797965835012669440000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E2.l.hi) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E2.a.hi)))) - (((q11EdgeS005G014082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * q11EdgeS005G014082E0.l.lo) + (q11EdgeS005G014082Yp * q11EdgeS005G014082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 0 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 5 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 6 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 7 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082PE.getD 8 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 0 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 1 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 2 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 4 dflt).l.hi) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G014082Xp * (q11EdgeS005G014082FE.getD 3 dflt).l.lo) + (q11EdgeS005G014082Yp * (q11EdgeS005G014082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G014082FS48.d.lo)) = q11EdgeS005G014082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G014082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G014082C q11LiteralS005G014082S = q11EdgeS005G014082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G014082C q11LiteralS005G014082S q11EdgeS005G014082X q11EdgeS005G014082Y q11EdgeS005G014082PE q11EdgeS005G014082FE q11EdgeS005G014082E0 q11EdgeS005G014082E2 q11LiteralS005G014082FS48 q11EdgeS005G014082W
    q11EdgeS005G014082X_exact q11EdgeS005G014082Y_exact q11EdgeS005G014082PE_exact q11EdgeS005G014082FE_exact q11EdgeS005G014082E0_exact q11EdgeS005G014082E2_exact q11LiteralS005G014082FS48_exact q11EdgeS005G014082WCore_exact
theorem q11EdgeS005G014082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G014082C q11LiteralS005G014082S = (q11EdgeS005G014082W, q11EdgeS005G014082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G014082C q11LiteralS005G014082S q11EdgeS005G014082X q11EdgeS005G014082Y q11EdgeS005G014082Xp q11EdgeS005G014082Yp q11EdgeS005G014082PE q11EdgeS005G014082FE q11EdgeS005G014082E0 q11EdgeS005G014082E2 q11LiteralS005G014082FS48 q11EdgeS005G014082W q11EdgeS005G014082D
    q11EdgeS005G014082X_exact q11EdgeS005G014082Y_exact q11EdgeS005G014082Xp_exact q11EdgeS005G014082Yp_exact q11EdgeS005G014082PE_exact q11EdgeS005G014082FE_exact q11EdgeS005G014082E0_exact q11EdgeS005G014082E2_exact q11LiteralS005G014082FS48_exact q11EdgeS005G014082WCore_exact q11EdgeS005G014082DCore_exact
def q11EdgeS005G014082TAtanMagnitude : Rat := ((172938751 : Rat) / 125000000)
def q11EdgeS005G014082TAtanReduced : Rat := ((125000000 : Rat) / 172938751)
def q11EdgeS005G014082TAtanRatio : Rat := ((-18816253 : Rat) / 1066755004)
def q11EdgeS005G014082TAtanDown : Rat := ((-19394039763 : Rat) / 1099511627776)
def q11EdgeS005G014082TAtanUp : Rat := ((-9697019881 : Rat) / 549755813888)
def q11EdgeS005G014082TAtanIndex : Nat := 3
theorem q11EdgeS005G014082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G014082T = q11EdgeS005G014082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G014082T = N3.frac (172938751) (125000000) := by simp only [q11LiteralS005G014082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (125000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 125000000 ≤ (172938751 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G014082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082TAtanMagnitude = N3.frac (172938751) (125000000) := by simp only [q11EdgeS005G014082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (172938751 : Int) * 125000000 = (172938751 : Int) * 125000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G014082T = q11EdgeS005G014082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G014082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082TAtanMagnitude = q11EdgeS005G014082TAtanReduced := by
  have hBridge1 : q11EdgeS005G014082TAtanMagnitude = N3.frac (172938751) (125000000) := by simp only [q11EdgeS005G014082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G014082TAtanReduced = N3.frac (125000000) (172938751) := by simp only [q11EdgeS005G014082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (125000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 125000000 < (172938751 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G014082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 125000000 * (172938751 : Int) = (125000000 : Int) * 1 * (172938751 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G014082TAtanMagnitude) = N3.frac (125000000) (172938751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G014082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G014082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G014082TAtanMagnitude) = N3.frac (125000000) (172938751) := hBridge14.trans hBridge13
  have hInt16 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125000000 : Int) * 172938751 = (125000000 : Int) * 172938751 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G014082TAtanMagnitude) = q11EdgeS005G014082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G014082TAtanIndex_exact : atIdx q11EdgeS005G014082TAtanReduced = q11EdgeS005G014082TAtanIndex := by
  have hBridge1 : q11EdgeS005G014082TAtanReduced = N3.frac (125000000) (172938751) := by simp only [q11EdgeS005G014082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (172938751 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 172938751 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (172938751 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 172938751 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (172938751 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 172938751 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G014082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G014082TAtanIndex]
theorem q11EdgeS005G014082TAtanRatio_exact : (q11EdgeS005G014082TAtanReduced - (q11EdgeS005G014082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082TAtanReduced * ((q11EdgeS005G014082TAtanIndex : Rat) / 4)) = q11EdgeS005G014082TAtanRatio := by
  have hBridge1 : q11EdgeS005G014082TAtanReduced = N3.frac (125000000) (172938751) := by simp only [q11EdgeS005G014082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G014082TAtanRatio = N3.frac (-18816253) (1066755004) := by simp only [q11EdgeS005G014082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G014082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G014082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G014082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G014082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (691755004 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((125000000 : Int) * 4 - (3 : Int) * 172938751) * (691755004 : Int) = (-18816253 : Int) * 172938751 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G014082TAtanReduced - ((q11EdgeS005G014082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-18816253) (691755004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125000000 : Int) * (3 : Int) * (172938751 : Int) = (93750000 : Int) * 172938751 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G014082TAtanReduced * ((q11EdgeS005G014082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (93750000) (172938751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 172938751 + (93750000 : Int) * 1) * (172938751 : Int) = (266688751 : Int) * 1 * 172938751 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G014082TAtanReduced * ((q11EdgeS005G014082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (266688751) (172938751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (691755004 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (172938751 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1066755004 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (266688751 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-18816253 : Int) * 172938751 * (1066755004 : Int) = (-18816253 : Int) * 691755004 * (266688751 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G014082TAtanReduced - ((q11EdgeS005G014082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082TAtanReduced * ((q11EdgeS005G014082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-18816253) (1066755004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1066755004 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1066755004 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-18816253 : Int) * 1066755004 = (-18816253 : Int) * 1066755004 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082TAtanReduced - ((q11EdgeS005G014082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082TAtanReduced * ((q11EdgeS005G014082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082TAtanDown_exact : rdn q11EdgeS005G014082TAtanRatio = q11EdgeS005G014082TAtanDown := by
  have hBridge1 : q11EdgeS005G014082TAtanRatio = N3.frac (-18816253) (1066755004) := by simp only [q11EdgeS005G014082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (1066755004 : Nat) := by decide +kernel
  have hInt3 : (-19394039763 : Int) * 1066755004 ≤ (-18816253 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-18816253 : Int) * 1099511627776 < ((-19394039763 : Int)+1) * 1066755004 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G014082TAtanRatio * (1099511627776 : Rat)⌋ = (-19394039763 : Int) := N3.floor_mul (-19394039763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G014082TAtanRatio) = N3.frac (-19394039763) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-19394039763 : Int) * 1099511627776 = (-19394039763 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G014082TAtanRatio) = q11EdgeS005G014082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G014082TAtanUp_exact : rup q11EdgeS005G014082TAtanRatio = q11EdgeS005G014082TAtanUp := by
  have hBridge1 : q11EdgeS005G014082TAtanRatio = N3.frac (-18816253) (1066755004) := by simp only [q11EdgeS005G014082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G014082TAtanRatio) = N3.frac (18816253) (1066755004) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-18816253) (1066755004))
  have hInt3 : 0 < (1066755004 : Nat) := by decide +kernel
  have hInt4 : (19394039762 : Int) * 1066755004 ≤ (18816253 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (18816253 : Int) * 1099511627776 < ((19394039762 : Int)+1) * 1066755004 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G014082TAtanRatio) * (1099511627776 : Rat)⌋ = (19394039762 : Int) := N3.floor_mul (19394039762 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G014082TAtanRatio) = N3.frac (-19394039762) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082TAtanUp = N3.frac (-9697019881) (549755813888) := by simp only [q11EdgeS005G014082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-19394039762 : Int) * 549755813888 = (-9697019881 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G014082TAtanRatio) = q11EdgeS005G014082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G014082TAtanH0 : Rat := ((142009016930175984461676107797528856095253030634206915233849178602706250040364377317114091223207159376618892797034132727251 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G014082TAtanH1 : Rat := ((117457361301242895253023723432264093327927210491648844981251830365847745804783921855986468008848623 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G014082TAtanH2 : Rat := ((19430999585281292303031956859812276942565439042511073594116951803530335651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G014082TAtanH3 : Rat := ((16072628688954950593298308290591538627439402368631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G014082TAtanH4 : Rat := ((13294798856755961495902415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G014082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082TAtanP1 : Rat := ((376128778328825096169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G014082TAtanP2 : Rat := ((141472857887134447303682846834552098476561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G014082TAtanP3 : Rat := ((53212013203775367686079878861907423835571841586053929217394809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G014082TAtanP4 : Rat := ((20014569518753339393343445519965821245784288620478999891279822616843568977066386721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G014082TAtanP5 : Rat := ((7528055581866034376222734372740373538491855511158154095227472019025162032975537870358196507030169571849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G014082TAtanP6 : Rat := ((2831518349198764070307325341673533767376972797228049076253437355476821617301790266194539663918161511093942964569624980146481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G014082TAtanH6_exact : hsum (-q11EdgeS005G014082TAtanDown ^ 2) 6 0 = q11EdgeS005G014082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G014082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G014082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G014082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G014082TAtanH5_exact : hsum (-q11EdgeS005G014082TAtanDown ^ 2) 5 1 = q11EdgeS005G014082TAtanH5 := by
  have hBridge1 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (-376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-376128778328825096169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH6)) = q11EdgeS005G014082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G014082TAtanDown ^ 2) 5 0 q11EdgeS005G014082TAtanH6 q11EdgeS005G014082TAtanH5
    q11EdgeS005G014082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_fd216fbd05ae4b47 : q11EdgeS005G014082TAtanH4 = N3.frac (13294798856755961495902415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanH4_exact : hsum (-q11EdgeS005G014082TAtanDown ^ 2) 4 2 = q11EdgeS005G014082TAtanH4 := by
  have hBridge1 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (-376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-376128778328825096169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-376128778328825096169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH5) = N3.frac (-376128778328825096169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-376128778328825096169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294798856755961495902415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH5)) = N3.frac (13294798856755961495902415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082TAtanH4 = N3.frac (13294798856755961495902415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd216fbd05ae4b47
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13294798856755961495902415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294798856755961495902415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH5)) = q11EdgeS005G014082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G014082TAtanDown ^ 2) 4 1 q11EdgeS005G014082TAtanH5 q11EdgeS005G014082TAtanH4
    q11EdgeS005G014082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b400cd0fad24f540 : q11EdgeS005G014082TAtanH3 = N3.frac (16072628688954950593298308290591538627439402368631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanH3_exact : hsum (-q11EdgeS005G014082TAtanDown ^ 2) 3 3 = q11EdgeS005G014082TAtanH3 := by
  have hBridge1 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (-376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082TAtanH4 = N3.frac (13294798856755961495902415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd216fbd05ae4b47
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-376128778328825096169 : Int) * (13294798856755961495902415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-555617383568786706032124183939226967979372015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH4) = N3.frac (-555617383568786706032124183939226967979372015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-555617383568786706032124183939226967979372015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072628688954950593298308290591538627439402368631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH4)) = N3.frac (16072628688954950593298308290591538627439402368631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082TAtanH3 = N3.frac (16072628688954950593298308290591538627439402368631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b400cd0fad24f540
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (16072628688954950593298308290591538627439402368631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072628688954950593298308290591538627439402368631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH4)) = q11EdgeS005G014082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G014082TAtanDown ^ 2) 3 2 q11EdgeS005G014082TAtanH4 q11EdgeS005G014082TAtanH3
    q11EdgeS005G014082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5211440c8b21e9f8 : q11EdgeS005G014082TAtanH2 = N3.frac (19430999585281292303031956859812276942565439042511073594116951803530335651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanH2_exact : hsum (-q11EdgeS005G014082TAtanDown ^ 2) 2 4 = q11EdgeS005G014082TAtanH2 := by
  have hBridge1 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (-376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082TAtanH3 = N3.frac (16072628688954950593298308290591538627439402368631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b400cd0fad24f540
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-376128778328825096169 : Int) * (16072628688954950593298308290591538627439402368631 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-863625456187064476863129671965346307376764624146989044143282137696377 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH3) = N3.frac (-863625456187064476863129671965346307376764624146989044143282137696377) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-863625456187064476863129671965346307376764624146989044143282137696377 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19430999585281292303031956859812276942565439042511073594116951803530335651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH3)) = N3.frac (19430999585281292303031956859812276942565439042511073594116951803530335651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082TAtanH2 = N3.frac (19430999585281292303031956859812276942565439042511073594116951803530335651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5211440c8b21e9f8
  have hInt23 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt25 : (19430999585281292303031956859812276942565439042511073594116951803530335651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19430999585281292303031956859812276942565439042511073594116951803530335651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH3)) = q11EdgeS005G014082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G014082TAtanDown ^ 2) 2 3 q11EdgeS005G014082TAtanH3 q11EdgeS005G014082TAtanH2
    q11EdgeS005G014082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_20bbb9b6c6d4a780 : q11EdgeS005G014082TAtanH1 = N3.frac (117457361301242895253023723432264093327927210491648844981251830365847745804783921855986468008848623) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanH1_exact : hsum (-q11EdgeS005G014082TAtanDown ^ 2) 1 5 = q11EdgeS005G014082TAtanH1 := by
  have hBridge1 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (-376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082TAtanH2 = N3.frac (19430999585281292303031956859812276942565439042511073594116951803530335651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5211440c8b21e9f8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (-376128778328825096169 : Int) * (19430999585281292303031956859812276942565439042511073594116951803530335651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-7308558135719759567490135687090991740512745989019121945152688124779704383769465092148924221019 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH2) = N3.frac (-7308558135719759567490135687090991740512745989019121945152688124779704383769465092148924221019) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt20 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-7308558135719759567490135687090991740512745989019121945152688124779704383769465092148924221019 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117457361301242895253023723432264093327927210491648844981251830365847745804783921855986468008848623 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH2)) = N3.frac (117457361301242895253023723432264093327927210491648844981251830365847745804783921855986468008848623) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082TAtanH1 = N3.frac (117457361301242895253023723432264093327927210491648844981251830365847745804783921855986468008848623) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20bbb9b6c6d4a780
  have hInt23 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt24 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt25 : (117457361301242895253023723432264093327927210491648844981251830365847745804783921855986468008848623 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117457361301242895253023723432264093327927210491648844981251830365847745804783921855986468008848623 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH2)) = q11EdgeS005G014082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G014082TAtanDown ^ 2) 1 4 q11EdgeS005G014082TAtanH2 q11EdgeS005G014082TAtanH1
    q11EdgeS005G014082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_7116b40000c1c7ff : q11EdgeS005G014082TAtanH0 = N3.frac (142009016930175984461676107797528856095253030634206915233849178602706250040364377317114091223207159376618892797034132727251) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanH0_exact : hsum (-q11EdgeS005G014082TAtanDown ^ 2) 0 6 = q11EdgeS005G014082TAtanH0 := by
  have hBridge1 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (-376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082TAtanH1 = N3.frac (117457361301242895253023723432264093327927210491648844981251830365847745804783921855986468008848623) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20bbb9b6c6d4a780
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (-376128778328825096169 : Int) * (117457361301242895253023723432264093327927210491648844981251830365847745804783921855986468008848623 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-14726364603987969399446662636796992880787971400377971837086007029369170561888387516403207200421352355781661466979408429 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH1) = N3.frac (-14726364603987969399446662636796992880787971400377971837086007029369170561888387516403207200421352355781661466979408429) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-14726364603987969399446662636796992880787971400377971837086007029369170561888387516403207200421352355781661466979408429 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142009016930175984461676107797528856095253030634206915233849178602706250040364377317114091223207159376618892797034132727251 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH1)) = N3.frac (142009016930175984461676107797528856095253030634206915233849178602706250040364377317114091223207159376618892797034132727251) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082TAtanH0 = N3.frac (142009016930175984461676107797528856095253030634206915233849178602706250040364377317114091223207159376618892797034132727251) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7116b40000c1c7ff
  have hInt23 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt25 : (142009016930175984461676107797528856095253030634206915233849178602706250040364377317114091223207159376618892797034132727251 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142009016930175984461676107797528856095253030634206915233849178602706250040364377317114091223207159376618892797034132727251 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G014082TAtanDown ^ 2)) * q11EdgeS005G014082TAtanH1)) = q11EdgeS005G014082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G014082TAtanDown ^ 2) 0 5 q11EdgeS005G014082TAtanH1 q11EdgeS005G014082TAtanH0
    q11EdgeS005G014082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G014082TAtanP0_exact : (q11EdgeS005G014082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G014082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_21ad0c67863fcae2 : q11EdgeS005G014082TAtanP1 = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanP1_exact : (q11EdgeS005G014082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082TAtanP1 := by
  have hBridge1 : q11EdgeS005G014082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge9 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (376128778328825096169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G014082TAtanP0 * (q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G014082TAtanP1 = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_21ad0c67863fcae2
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (376128778328825096169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (376128778328825096169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082TAtanP0 * (q11EdgeS005G014082TAtanDown ^ 2)) = q11EdgeS005G014082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082TAtanDown ^ 2) 0 q11EdgeS005G014082TAtanP0 q11EdgeS005G014082TAtanP1 q11EdgeS005G014082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_e60e8a4a9ad0b032 : q11EdgeS005G014082TAtanP2 = N3.frac (141472857887134447303682846834552098476561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanP2_exact : (q11EdgeS005G014082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082TAtanP2 := by
  have hBridge1 : q11EdgeS005G014082TAtanP1 = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_21ad0c67863fcae2
  have hBridge2 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge9 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (376128778328825096169 : Int) * (376128778328825096169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (141472857887134447303682846834552098476561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G014082TAtanP1 * (q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (141472857887134447303682846834552098476561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G014082TAtanP2 = N3.frac (141472857887134447303682846834552098476561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e60e8a4a9ad0b032
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141472857887134447303682846834552098476561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (141472857887134447303682846834552098476561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082TAtanP1 * (q11EdgeS005G014082TAtanDown ^ 2)) = q11EdgeS005G014082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082TAtanDown ^ 2) 1 q11EdgeS005G014082TAtanP1 q11EdgeS005G014082TAtanP2 q11EdgeS005G014082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_01696c8cdfba5c18 : q11EdgeS005G014082TAtanP3 = N3.frac (53212013203775367686079878861907423835571841586053929217394809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanP3_exact : (q11EdgeS005G014082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082TAtanP3 := by
  have hBridge1 : q11EdgeS005G014082TAtanP2 = N3.frac (141472857887134447303682846834552098476561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e60e8a4a9ad0b032
  have hBridge2 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge9 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (141472857887134447303682846834552098476561 : Int) * (376128778328825096169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (53212013203775367686079878861907423835571841586053929217394809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G014082TAtanP2 * (q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (53212013203775367686079878861907423835571841586053929217394809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G014082TAtanP3 = N3.frac (53212013203775367686079878861907423835571841586053929217394809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01696c8cdfba5c18
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53212013203775367686079878861907423835571841586053929217394809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (53212013203775367686079878861907423835571841586053929217394809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082TAtanP2 * (q11EdgeS005G014082TAtanDown ^ 2)) = q11EdgeS005G014082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082TAtanDown ^ 2) 2 q11EdgeS005G014082TAtanP2 q11EdgeS005G014082TAtanP3 q11EdgeS005G014082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_16f8bfe9f01d0ba3 : q11EdgeS005G014082TAtanP4 = N3.frac (20014569518753339393343445519965821245784288620478999891279822616843568977066386721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanP4_exact : (q11EdgeS005G014082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082TAtanP4 := by
  have hBridge1 : q11EdgeS005G014082TAtanP3 = N3.frac (53212013203775367686079878861907423835571841586053929217394809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01696c8cdfba5c18
  have hBridge2 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge9 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (53212013203775367686079878861907423835571841586053929217394809 : Int) * (376128778328825096169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20014569518753339393343445519965821245784288620478999891279822616843568977066386721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G014082TAtanP3 * (q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (20014569518753339393343445519965821245784288620478999891279822616843568977066386721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G014082TAtanP4 = N3.frac (20014569518753339393343445519965821245784288620478999891279822616843568977066386721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16f8bfe9f01d0ba3
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20014569518753339393343445519965821245784288620478999891279822616843568977066386721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20014569518753339393343445519965821245784288620478999891279822616843568977066386721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082TAtanP3 * (q11EdgeS005G014082TAtanDown ^ 2)) = q11EdgeS005G014082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082TAtanDown ^ 2) 3 q11EdgeS005G014082TAtanP3 q11EdgeS005G014082TAtanP4 q11EdgeS005G014082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_b6581d46ca1f7abc : q11EdgeS005G014082TAtanP5 = N3.frac (7528055581866034376222734372740373538491855511158154095227472019025162032975537870358196507030169571849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanP5_exact : (q11EdgeS005G014082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082TAtanP5 := by
  have hBridge1 : q11EdgeS005G014082TAtanP4 = N3.frac (20014569518753339393343445519965821245784288620478999891279822616843568977066386721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16f8bfe9f01d0ba3
  have hBridge2 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge9 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (20014569518753339393343445519965821245784288620478999891279822616843568977066386721 : Int) * (376128778328825096169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7528055581866034376222734372740373538491855511158154095227472019025162032975537870358196507030169571849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G014082TAtanP4 * (q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (7528055581866034376222734372740373538491855511158154095227472019025162032975537870358196507030169571849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G014082TAtanP5 = N3.frac (7528055581866034376222734372740373538491855511158154095227472019025162032975537870358196507030169571849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6581d46ca1f7abc
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7528055581866034376222734372740373538491855511158154095227472019025162032975537870358196507030169571849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7528055581866034376222734372740373538491855511158154095227472019025162032975537870358196507030169571849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082TAtanP4 * (q11EdgeS005G014082TAtanDown ^ 2)) = q11EdgeS005G014082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082TAtanDown ^ 2) 4 q11EdgeS005G014082TAtanP4 q11EdgeS005G014082TAtanP5 q11EdgeS005G014082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_6748ca74d22be7e1 : q11EdgeS005G014082TAtanP6 = N3.frac (2831518349198764070307325341673533767376972797228049076253437355476821617301790266194539663918161511093942964569624980146481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanP6_exact : (q11EdgeS005G014082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082TAtanP6 := by
  have hBridge1 : q11EdgeS005G014082TAtanP5 = N3.frac (7528055581866034376222734372740373538491855511158154095227472019025162032975537870358196507030169571849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6581d46ca1f7abc
  have hBridge2 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-19394039763 : Int) * (-19394039763 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (376128778328825096169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G014082TAtanDown ^ 2) = (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanDown) := pow_two q11EdgeS005G014082TAtanDown
  have hBridge9 : (q11EdgeS005G014082TAtanDown ^ 2) = N3.frac (376128778328825096169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (7528055581866034376222734372740373538491855511158154095227472019025162032975537870358196507030169571849 : Int) * (376128778328825096169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2831518349198764070307325341673533767376972797228049076253437355476821617301790266194539663918161511093942964569624980146481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G014082TAtanP5 * (q11EdgeS005G014082TAtanDown ^ 2)) = N3.frac (2831518349198764070307325341673533767376972797228049076253437355476821617301790266194539663918161511093942964569624980146481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G014082TAtanP6 = N3.frac (2831518349198764070307325341673533767376972797228049076253437355476821617301790266194539663918161511093942964569624980146481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6748ca74d22be7e1
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2831518349198764070307325341673533767376972797228049076253437355476821617301790266194539663918161511093942964569624980146481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2831518349198764070307325341673533767376972797228049076253437355476821617301790266194539663918161511093942964569624980146481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082TAtanP5 * (q11EdgeS005G014082TAtanDown ^ 2)) = q11EdgeS005G014082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082TAtanDown ^ 2) 5 q11EdgeS005G014082TAtanP5 q11EdgeS005G014082TAtanP6 q11EdgeS005G014082TAtanP5_exact hBridge19
def q11EdgeS005G014082TAtanSeries : QI := ⟨((-43283982035221604226834182493417207326347059536120747990602091822125070958679737948017707197438033896829266196392553993478486836655091532099621390445986435909 : Rat) / (715 * 2 ^ 520)), ((-43283982032989554013352207444239422562592246068026774970363221906970372619351581950616444604182226055327566478750371694847039770781681314713764783263351319739 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G014082TAtanShifted : QI := ⟨((146481897529292334092904489948011455127031314369550547932681307386187977078955072155235582832944192747910462813068573454288346670194657080049612560701108877443629537518608843 : Rat) / (68187713623046875 * 2 ^ 520)), ((146481897529505198989291222069734103531807014271490471323585990788722073799000798615125957424897515147062790807336862286193314025655383305343165695418338130862837607807655477 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G014082TAtanPositive : QI := ⟨((221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843 : Rat) / (68187713623046875 * 2 ^ 520)), ((221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G014082TAtanValue : QI := ⟨((519481951689 : Rat) / 549755813888), ((259740975845 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_502bd699444dcd58 : q11EdgeS005G014082TAtanSeries.lo = N3.frac (-43283982035221604226834182493417207326347059536120747990602091822125070958679737948017707197438033896829266196392553993478486836655091532099621390445986435909) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_55128be3b1f58e8c : q11EdgeS005G014082TAtanSeries.hi = N3.frac (-43283982032989554013352207444239422562592246068026774970363221906970372619351581950616444604182226055327566478750371694847039770781681314713764783263351319739) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G014082TAtanSeries_exact : atser q11EdgeS005G014082TAtanRatio = q11EdgeS005G014082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G014082TAtanRatio q11EdgeS005G014082TAtanDown q11EdgeS005G014082TAtanUp q11EdgeS005G014082TAtanH0 q11EdgeS005G014082TAtanP6 q11EdgeS005G014082TAtanSeries
    q11EdgeS005G014082TAtanDown_exact q11EdgeS005G014082TAtanUp_exact q11EdgeS005G014082TAtanH0_exact q11EdgeS005G014082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G014082TAtanSeries.lo = N3.frac (-43283982035221604226834182493417207326347059536120747990602091822125070958679737948017707197438033896829266196392553993478486836655091532099621390445986435909) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_502bd699444dcd58
      have hBridge3 : q11EdgeS005G014082TAtanSeries.hi = N3.frac (-43283982032989554013352207444239422562592246068026774970363221906970372619351581950616444604182226055327566478750371694847039770781681314713764783263351319739) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55128be3b1f58e8c
      have hBridge4 : q11EdgeS005G014082TAtanDown = N3.frac (-19394039763) (1099511627776) := by simp only [q11EdgeS005G014082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G014082TAtanUp = N3.frac (-9697019881) (549755813888) := by simp only [q11EdgeS005G014082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G014082TAtanH0 = N3.frac (142009016930175984461676107797528856095253030634206915233849178602706250040364377317114091223207159376618892797034132727251) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7116b40000c1c7ff
      have hBridge7 : q11EdgeS005G014082TAtanP6 = N3.frac (2831518349198764070307325341673533767376972797228049076253437355476821617301790266194539663918161511093942964569624980146481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6748ca74d22be7e1
      have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-19394039763 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
      have hBridge11 : q11EdgeS005G014082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G014082TAtanDown) = N3.frac (19394039763) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19394039763) (1099511627776))
      have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
      have hInt15 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
      have hInt16 : (-19394039763 : Int) * (142009016930175984461676107797528856095253030634206915233849178602706250040364377317114091223207159376618892797034132727251 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-2754128521048373237237416584252348988251242191666066022014841413365773792691447088696845945590488957336425099402714258580525527681513 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanH0) = N3.frac (-2754128521048373237237416584252348988251242191666066022014841413365773792691447088696845945590488957336425099402714258580525527681513) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (19394039763 : Int) * (2831518349198764070307325341673533767376972797228049076253437355476821617301790266194539663918161511093942964569624980146481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (54914579454024949569995995306594074849232202640010119963774583137547044270808889193663256935509480724012095483317407046958938078524003 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G014082TAtanDown) * q11EdgeS005G014082TAtanP6) = N3.frac (54914579454024949569995995306594074849232202640010119963774583137547044270808889193663256935509480724012095483317407046958938078524003) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (54914579454024949569995995306594074849232202640010119963774583137547044270808889193663256935509480724012095483317407046958938078524003 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (54914579454024949569995995306594074849232202640010119963774583137547044270808889193663256935509480724012095483317407046958938078524003 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G014082TAtanDown) * q11EdgeS005G014082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (54914579454024949569995995306594074849232202640010119963774583137547044270808889193663256935509480724012095483317407046958938078524003) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
      have hInt34 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt36 : ((-2754128521048373237237416584252348988251242191666066022014841413365773792691447088696845945590488957336425099402714258580525527681513 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (54914579454024949569995995306594074849232202640010119963774583137547044270808889193663256935509480724012095483317407046958938078524003 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-43283982035221604226834182493417207326347059536120747990602091822125070958679737948017707197438033896829266196392553993478486836655091532099621390445986435909 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanH0) - (((-q11EdgeS005G014082TAtanDown) * q11EdgeS005G014082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-43283982035221604226834182493417207326347059536120747990602091822125070958679737948017707197438033896829266196392553993478486836655091532099621390445986435909) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
      have hInt39 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt41 : ((-2754128521048373237237416584252348988251242191666066022014841413365773792691447088696845945590488957336425099402714258580525527681513 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (54914579454024949569995995306594074849232202640010119963774583137547044270808889193663256935509480724012095483317407046958938078524003 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-43283982035221604226828141889677264581894359976637022642368676279834669845483722743872577022568244919017963238129647950598845506151926617324455907257348795579 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanH0) + (((-q11EdgeS005G014082TAtanDown) * q11EdgeS005G014082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-43283982035221604226828141889677264581894359976637022642368676279834669845483722743872577022568244919017963238129647950598845506151926617324455907257348795579) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-9697019881 : Int) * 1099511627776 - (-19394039763 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have hBridge47 : (q11EdgeS005G014082TAtanUp - q11EdgeS005G014082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt51 : ((-43283982035221604226828141889677264581894359976637022642368676279834669845483722743872577022568244919017963238129647950598845506151926617324455907257348795579 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-43283982032989554013352207444239422562592246068026774970363221906970372619351581950616444604182226055327566478750371694847039770781681314713764783263351319739 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanH0) + (((-q11EdgeS005G014082TAtanDown) * q11EdgeS005G014082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G014082TAtanUp - q11EdgeS005G014082TAtanDown)) = N3.frac (-43283982032989554013352207444239422562592246068026774970363221906970372619351581950616444604182226055327566478750371694847039770781681314713764783263351319739) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt55 : (-43283982035221604226834182493417207326347059536120747990602091822125070958679737948017707197438033896829266196392553993478486836655091532099621390445986435909 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-43283982035221604226834182493417207326347059536120747990602091822125070958679737948017707197438033896829266196392553993478486836655091532099621390445986435909 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanH0) - (((-q11EdgeS005G014082TAtanDown) * q11EdgeS005G014082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G014082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt59 : (-43283982032989554013352207444239422562592246068026774970363221906970372619351581950616444604182226055327566478750371694847039770781681314713764783263351319739 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-43283982032989554013352207444239422562592246068026774970363221906970372619351581950616444604182226055327566478750371694847039770781681314713764783263351319739 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G014082TAtanDown * q11EdgeS005G014082TAtanH0) + (((-q11EdgeS005G014082TAtanDown) * q11EdgeS005G014082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G014082TAtanUp - q11EdgeS005G014082TAtanDown)) = q11EdgeS005G014082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_1db9b14be231c0bd : q11EdgeS005G014082TAtanShifted.lo = N3.frac (146481897529292334092904489948011455127031314369550547932681307386187977078955072155235582832944192747910462813068573454288346670194657080049612560701108877443629537518608843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_d454260af8f9766a : q11EdgeS005G014082TAtanShifted.hi = N3.frac (146481897529505198989291222069734103531807014271490471323585990788722073799000798615125957424897515147062790807336862286193314025655383305343165695418338130862837607807655477) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G014082TAtanShifted_exact : atanS q11EdgeS005G014082TAtanReduced = q11EdgeS005G014082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G014082TAtanReduced q11EdgeS005G014082TAtanRatio q11EdgeS005G014082TAtanIndex q11EdgeS005G014082TAtanSeries q11EdgeS005G014082TAtanShifted
    q11EdgeS005G014082TAtanIndex_exact q11EdgeS005G014082TAtanRatio_exact q11EdgeS005G014082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G014082TAtanShifted.lo = N3.frac (146481897529292334092904489948011455127031314369550547932681307386187977078955072155235582832944192747910462813068573454288346670194657080049612560701108877443629537518608843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1db9b14be231c0bd
      have hBridge3 : q11EdgeS005G014082TAtanShifted.hi = N3.frac (146481897529505198989291222069734103531807014271490471323585990788722073799000798615125957424897515147062790807336862286193314025655383305343165695418338130862837607807655477) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d454260af8f9766a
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
      have hBridge22 : q11EdgeS005G014082TAtanSeries.lo = N3.frac (-43283982035221604226834182493417207326347059536120747990602091822125070958679737948017707197438033896829266196392553993478486836655091532099621390445986435909) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_502bd699444dcd58
      have hBridge23 : q11EdgeS005G014082TAtanSeries.hi = N3.frac (-43283982032989554013352207444239422562592246068026774970363221906970372619351581950616444604182226055327566478750371694847039770781681314713764783263351319739) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55128be3b1f58e8c
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
      have hInt27 : ((321750554396642193401 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-43283982035221604226834182493417207326347059536120747990602091822125070958679737948017707197438033896829266196392553993478486836655091532099621390445986435909 : Int) * 500000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (146481897529292334092904489948011455127031314369550547932681307386187977078955072155235582832944192747910462813068573454288346670194657080049612560701108877443629537518608843 : Int) * 500000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G014082TAtanSeries.lo) = N3.frac (146481897529292334092904489948011455127031314369550547932681307386187977078955072155235582832944192747910462813068573454288346670194657080049612560701108877443629537518608843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
      have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
      have hInt32 : ((643501108793284386803 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-43283982032989554013352207444239422562592246068026774970363221906970372619351581950616444604182226055327566478750371694847039770781681314713764783263351319739 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (146481897529505198989291222069734103531807014271490471323585990788722073799000798615125957424897515147062790807336862286193314025655383305343165695418338130862837607807655477 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G014082TAtanSeries.hi) = N3.frac (146481897529505198989291222069734103531807014271490471323585990788722073799000798615125957424897515147062790807336862286193314025655383305343165695418338130862837607807655477) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
      have hInt35 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
      have hInt36 : (146481897529292334092904489948011455127031314369550547932681307386187977078955072155235582832944192747910462813068573454288346670194657080049612560701108877443629537518608843 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (146481897529292334092904489948011455127031314369550547932681307386187977078955072155235582832944192747910462813068573454288346670194657080049612560701108877443629537518608843 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G014082TAtanSeries.lo) = q11EdgeS005G014082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
      have hInt39 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
      have hInt40 : (146481897529505198989291222069734103531807014271490471323585990788722073799000798615125957424897515147062790807336862286193314025655383305343165695418338130862837607807655477 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (146481897529505198989291222069734103531807014271490471323585990788722073799000798615125957424897515147062790807336862286193314025655383305343165695418338130862837607807655477 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G014082TAtanSeries.hi) = q11EdgeS005G014082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G014082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_7c1ca5b106c702a4 : q11EdgeS005G014082TAtanPositive.lo = N3.frac (221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c4fc3d6b06fed0d : q11EdgeS005G014082TAtanPositive.hi = N3.frac (221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G014082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082TAtanPositive_exact : atanP q11EdgeS005G014082TAtanMagnitude = q11EdgeS005G014082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082TAtanMagnitude q11EdgeS005G014082TAtanReduced q11EdgeS005G014082TAtanShifted q11EdgeS005G014082TAtanPositive q11EdgeS005G014082TAtanReduced_exact q11EdgeS005G014082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G014082TAtanMagnitude = N3.frac (172938751) (125000000) := by simp only [q11EdgeS005G014082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082TAtanShifted.lo = N3.frac (146481897529292334092904489948011455127031314369550547932681307386187977078955072155235582832944192747910462813068573454288346670194657080049612560701108877443629537518608843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1db9b14be231c0bd
  have hBridge3 : q11EdgeS005G014082TAtanShifted.hi = N3.frac (146481897529505198989291222069734103531807014271490471323585990788722073799000798615125957424897515147062790807336862286193314025655383305343165695418338130862837607807655477) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d454260af8f9766a
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (125000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 125000000 < (172938751 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G014082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (146481897529505198989291222069734103531807014271490471323585990788722073799000798615125957424897515147062790807336862286193314025655383305343165695418338130862837607807655477 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082TAtanShifted.hi) = N3.frac (221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (146481897529292334092904489948011455127031314369550547932681307386187977078955072155235582832944192747910462813068573454288346670194657080049612560701108877443629537518608843 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082TAtanShifted.lo) = N3.frac (221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G014082TAtanPositive.lo = N3.frac (221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c1ca5b106c702a4
  have hBridge46 : q11EdgeS005G014082TAtanPositive.hi = N3.frac (221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c4fc3d6b06fed0d
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G014082TAtanShifted.hi) = q11EdgeS005G014082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G014082TAtanShifted.lo) = q11EdgeS005G014082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G014082TAtanValue_exact : atanI q11LiteralS005G014082T = q11EdgeS005G014082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G014082T q11EdgeS005G014082TAtanMagnitude q11EdgeS005G014082TAtanPositive q11EdgeS005G014082TAtanValue q11EdgeS005G014082TAtanMagnitude_exact q11EdgeS005G014082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G014082T = N3.frac (172938751) (125000000) := by simp only [q11LiteralS005G014082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082TAtanPositive.lo = N3.frac (221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c1ca5b106c702a4
  have hBridge3 : q11EdgeS005G014082TAtanPositive.hi = N3.frac (221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c4fc3d6b06fed0d
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (125000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 125000000 ≤ (172938751 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G014082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt10 : (1038963903378 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 100952991170299880878629703324811963309145685249890069565771106222646645576930389807113702630361472550189994106167634127537040475768021226088019636183572802270137289348743168 rfl
  have hInt11 : (221158943398439196724565422817018252927390331981397251817489919158462325473772243489772549681449903130503508018025885244127784632435602336039433859797772093636923022861328843 : Int) * 1099511627776 < ((1038963903378 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133094437294274262827313359998361376074344221042189062882284226596226920866003840867040108970940674686098403808952910949621993367262784377224970086456811197729862710651256831 rfl
  have hBridge12 : (rdn q11EdgeS005G014082TAtanPositive.lo) = N3.frac (1038963903378) 1099511627776 := root129_rdn_cert (1038963903378 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : ((1038963903380 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 100952992714960498376576122226112168475495338288890314134258858469888441967481449317994724443602717097393832961876769434330077049581490306334553524118303212343061524430979071 rfl
  have hInt15 : (221158943398652061622122392081063772050695747199953041905312052092456817856058246613757292105617896683026605070300684812214193977471931286718782163730155375072696041763577397 : Int) * 1099511627776 ≤ (1038963903380 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133094435749613645329366941097061170907994568003188818313796474348985124475452781356159087157699430138894564953243775642828956793449315296978436198522080787656938475569020928 rfl
  have hBridge16 : (rup q11EdgeS005G014082TAtanPositive.hi) = N3.frac (1038963903380) 1099511627776 := root129_rup_cert (1038963903380 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G014082TAtanValue.lo = N3.frac (519481951689) (549755813888) := by simp only [q11EdgeS005G014082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G014082TAtanValue.hi = N3.frac (259740975845) (274877906944) := by simp only [q11EdgeS005G014082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1038963903378 : Int) * 549755813888 = (519481951689 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G014082TAtanPositive.lo) = q11EdgeS005G014082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1038963903380 : Int) * 274877906944 = (259740975845 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G014082TAtanPositive.hi) = q11EdgeS005G014082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G014082T : QI := ⟨((519481951689 : Rat) / 274877906944), ((259740975845 : Rat) / 137438953472)⟩
theorem q11EdgeS005G014082T_exact : smul 2 (atanI q11LiteralS005G014082T) = q11EdgeS005G014082T := by
  exact q11TFromAtan082_exact q11LiteralS005G014082T q11EdgeS005G014082TAtanValue q11EdgeS005G014082T q11EdgeS005G014082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G014082TAtanValue.lo = N3.frac (519481951689) (549755813888) := by simp only [q11EdgeS005G014082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G014082TAtanValue.hi = N3.frac (259740975845) (274877906944) := by simp only [q11EdgeS005G014082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G014082T.lo = N3.frac (519481951689) (274877906944) := by simp only [q11EdgeS005G014082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G014082T.hi = N3.frac (259740975845) (137438953472) := by simp only [q11EdgeS005G014082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (519481951689 : Int) * (274877906944 : Int) = (519481951689 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G014082TAtanValue.lo) = N3.frac (519481951689) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (519481951689 : Int) * 274877906944 = (519481951689 : Int) * 274877906944 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G014082TAtanValue.lo) = q11EdgeS005G014082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (259740975845 : Int) * (137438953472 : Int) = (259740975845 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G014082TAtanValue.hi) = N3.frac (259740975845) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (259740975845 : Int) * 137438953472 = (259740975845 : Int) * 137438953472 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G014082TAtanValue.hi) = q11EdgeS005G014082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
