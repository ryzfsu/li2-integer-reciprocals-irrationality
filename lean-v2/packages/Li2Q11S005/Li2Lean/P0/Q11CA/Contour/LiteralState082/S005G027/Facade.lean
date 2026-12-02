/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.Edges08_08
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

def q11EdgeS005G027082PE : List EV := [q11EdgeS005G027082P00, q11EdgeS005G027082P01, q11EdgeS005G027082P02, q11EdgeS005G027082P03, q11EdgeS005G027082P04, q11EdgeS005G027082P05, q11EdgeS005G027082P06, q11EdgeS005G027082P07, q11EdgeS005G027082P08]
def q11EdgeS005G027082FE : List EV := [q11EdgeS005G027082F00, q11EdgeS005G027082F01, q11EdgeS005G027082F02, q11EdgeS005G027082F03, q11EdgeS005G027082F04]
theorem q11EdgeS005G027082PE_exact : q11PEdges q11EdgeS005G027082X q11EdgeS005G027082Y = q11EdgeS005G027082PE := by
  change [edge (q11EdgeS005G027082X - pinnedEdge 0) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X - pinnedEdge 1) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X - pinnedEdge 2) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X - pinnedEdge 3) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X - pinnedEdge 4) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X - pinnedEdge 5) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X - pinnedEdge 6) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X - pinnedEdge 7) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X - pinnedEdge 8) q11EdgeS005G027082Y] = q11EdgeS005G027082PE
  rw [q11EdgeS005G027082P00_exact, q11EdgeS005G027082P01_exact, q11EdgeS005G027082P02_exact, q11EdgeS005G027082P03_exact, q11EdgeS005G027082P04_exact, q11EdgeS005G027082P05_exact, q11EdgeS005G027082P06_exact, q11EdgeS005G027082P07_exact, q11EdgeS005G027082P08_exact]
  rfl
theorem q11EdgeS005G027082FE_exact : q11FEdges q11EdgeS005G027082X q11EdgeS005G027082Y = q11EdgeS005G027082FE := by
  change [edge (q11EdgeS005G027082X + frequencyEdge 0) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X + frequencyEdge 1) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X + frequencyEdge 2) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X + frequencyEdge 3) q11EdgeS005G027082Y, edge (q11EdgeS005G027082X + frequencyEdge 4) q11EdgeS005G027082Y] = q11EdgeS005G027082FE
  rw [q11EdgeS005G027082F00_exact, q11EdgeS005G027082F01_exact, q11EdgeS005G027082F02_exact, q11EdgeS005G027082F03_exact, q11EdgeS005G027082F04_exact]
  rfl
def q11EdgeS005G027082W : QI := ⟨((-10696165998695340347104505785494402327397653773419607 : Rat) / 5518361587244455424824442880000000000000000000000000), ((-10696165995737598777709544273664318300127249890331433 : Rat) / 5518361587244455424824442880000000000000000000000000)⟩
def q11EdgeS005G027082D : QI := ⟨((18690035191609017302029492877833423066738975203 : Rat) / 7534403020451096473360306012160000000000000000), ((18690035212231694786409517848476737200528398987 : Rat) / 7534403020451096473360306012160000000000000000)⟩
theorem q11EdgeS005G027082WCore_exact : q11WIcore q11EdgeS005G027082X q11EdgeS005G027082PE q11EdgeS005G027082FE q11EdgeS005G027082E0 q11EdgeS005G027082E2 q11LiteralS005G027082FS48 = q11EdgeS005G027082W := by
  exact q11WICore082_exact q11EdgeS005G027082X q11EdgeS005G027082PE q11EdgeS005G027082FE q11EdgeS005G027082E0 q11EdgeS005G027082E2 q11LiteralS005G027082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G027082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G027082X = (Li2Lean.P0.Q11Data.N3.frac (1137259111712085195361) (13704999256244439445000)) := by unfold q11EdgeS005G027082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G027082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (74572133111) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (74572133113) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G027082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (61910596343) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (123821192689) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G027082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (163533614911) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (81766807457) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G027082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (191567094555) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (95783547301) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G027082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (206881273997) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (206881274001) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G027082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (104602711881) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (209205423765) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G027082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (198737059849) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (198737059855) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G027082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10995470843) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (175927533505) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G027082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (35336812149) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (141347248599) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G027082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-99006189011) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-6187886813) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G027082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (50736497765) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (50736497857) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G027082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (225536998689) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (902147994761) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G027082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2160439364391) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2160439364397) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G027082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3718861649115) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3718861656487) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G027082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-37768200327) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-9442050081) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G027082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8758668077) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (-280277378459) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G027082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-161606068053) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-323212136027) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G027082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((74572133111 : Int) * (1099511627776) - (141347248599) * (1099511627776)) * (34359738368) = (-2086722359) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (74572133111) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (141347248599) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2086722359) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((74572133113 : Int) * (274877906944) - (35336812149) * (1099511627776)) * (1099511627776) = (-66775115483) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (74572133113) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (35336812149) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-66775115483) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2086722359) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (-66775115483) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-37768200327 : Int) * (1099511627776) - (-280277378459) * (1099511627776)) * (274877906944) = (60627294533) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-37768200327) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-280277378459) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (60627294533) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-9442050081 : Int) * (34359738368) - (-8758668077) * (274877906944)) * (274877906944) = (60627294535) * (274877906944) * (34359738368) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-9442050081) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-8758668077) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (60627294535) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082E0.g q11EdgeS005G027082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (60627294533) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (60627294535) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-2086722359 : Int) * (274877906944) + (60627294533) * (34359738368)) * (274877906944) = (43933515661) * (34359738368) * (274877906944) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-2086722359) (34359738368)) + (Li2Lean.P0.Q11Data.N3.frac (60627294533) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (43933515661) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-66775115483 : Int) * (274877906944) + (60627294535) * (1099511627776)) * (1099511627776) = (175734062657) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-66775115483) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (60627294535) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (175734062657) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082E0.g q11EdgeS005G027082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (43933515661) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (175734062657) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (7185366650057884667740160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((1137259111712085195361 : Int) * (1257187716482548928405104471)) * (7185366650057884667740160000000000000000000000000) = (1429748185702288402028917091982175300381649559031) * (13704999256244439445000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (1137259111712085195361) (13704999256244439445000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1429748185702288402028917091982175300381649559031) (7185366650057884667740160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (898170831257235583467520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((1137259111712085195361 : Int) * (157148464642155793327314923)) * (898170831257235583467520000000000000000000000000) = (178718523305856125788312610395692440162025672203) * (13704999256244439445000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (1137259111712085195361) (13704999256244439445000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (178718523305856125788312610395692440162025672203) (898170831257235583467520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (13704999256244439445000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (13704999256244439445000) ≤ (1137259111712085195361) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (1137259111712085195361) (13704999256244439445000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G027082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1429748185702288402028917091982175300381649559031) (7185366650057884667740160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (178718523305856125788312610395692440162025672203) (898170831257235583467520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-99006189011 : Int) * (274877906944) - (-9442050081) * (549755813888)) * (549755813888) = (-80122088849) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-99006189011) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-9442050081) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-80122088849) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-6187886813 : Int) * (1099511627776) - (-37768200327) * (34359738368)) * (1099511627776) = (-160244177689) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-6187886813) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (-37768200327) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-160244177689) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F00.g q11EdgeS005G027082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-80122088849) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-160244177689) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (7185366650057884667740160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (7185366650057884667740160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((1429748185702288402028917091982175300381649559031 : Int) * (549755813888) + (-80122088849) * (7185366650057884667740160000000000000000000000000)) * (7185366650057884667740160000000000000000000000000) = (382544007765452259227164764249135444424618309031) * (7185366650057884667740160000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (1429748185702288402028917091982175300381649559031) (7185366650057884667740160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-80122088849) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (382544007765452259227164764249135444424618309031) (7185366650057884667740160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (898170831257235583467520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (449085415628617791733760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((178718523305856125788312610395692440162025672203 : Int) * (1099511627776) + (-160244177689) * (898170831257235583467520000000000000000000000000)) * (449085415628617791733760000000000000000000000000) = (23909000535551771224466276095133350436847797039) * (898170831257235583467520000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (178718523305856125788312610395692440162025672203) (898170831257235583467520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-160244177689) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (23909000535551771224466276095133350436847797039) (449085415628617791733760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G027082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F00.g q11EdgeS005G027082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (382544007765452259227164764249135444424618309031) (7185366650057884667740160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (23909000535551771224466276095133350436847797039) (449085415628617791733760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (7185366650057884667740160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (7185366650057884667740160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((382544007765452259227164764249135444424618309031 : Int) * (2000000000000000000000) + (1693147180559945309417) * (7185366650057884667740160000000000000000000000000)) * (7185366650057884667740160000000000000000000000000) = (6465485650182935566272536698242667509103161669031) * (7185366650057884667740160000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (382544007765452259227164764249135444424618309031) (7185366650057884667740160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6465485650182935566272536698242667509103161669031) (7185366650057884667740160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (449085415628617791733760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (449085415628617791733760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((23909000535551771224466276095133350436847797039 : Int) * (1000000000000000000000) + (846573590279972654709) * (449085415628617791733760000000000000000000000000)) * (449085415628617791733760000000000000000000000000) = (404092853186644477915026564677543413375123637039) * (449085415628617791733760000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (23909000535551771224466276095133350436847797039) (449085415628617791733760000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (404092853186644477915026564677543413375123637039) (449085415628617791733760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G027082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F00.g q11EdgeS005G027082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6465485650182935566272536698242667509103161669031) (7185366650057884667740160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (404092853186644477915026564677543413375123637039) (449085415628617791733760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0168 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((74572133111 : Int) * (1099511627776) - (123821192689) * (1099511627776)) * (549755813888) = (-24624529789) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (74572133111) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (123821192689) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-24624529789) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((74572133113 : Int) * (549755813888) - (61910596343) * (1099511627776)) * (1099511627776) = (-49249059573) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (74572133113) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (61910596343) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-49249059573) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-24624529789) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-49249059573) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-24624529789)) * (51539607552000000000000) = (-172371708523) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-24624529789) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-172371708523) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-49249059573)) * (34359738368000000000000) = (-114914472337) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-49249059573) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-114914472337) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-172371708523) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-114914472337) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0221 : ((61910596343 : Int) * (549755813888) - (81766807457) * (549755813888)) * (274877906944) = (-9928105557) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (61910596343) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (81766807457) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-9928105557) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((123821192689 : Int) * (1099511627776) - (163533614911) * (1099511627776)) * (549755813888) = (-19856211111) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (123821192689) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (163533614911) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-19856211111) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9928105557) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-19856211111) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-9928105557)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-9928105557) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-19856211111)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-19856211111) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((163533614911 : Int) * (549755813888) - (95783547301) * (1099511627776)) * (1099511627776) = (-28033479691) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (163533614911) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (95783547301) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-28033479691) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((81766807457 : Int) * (1099511627776) - (191567094555) * (549755813888)) * (1099511627776) = (-28033479641) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (81766807457) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (191567094555) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-28033479641) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-28033479691) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-28033479641) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-28033479691)) * (16492674416640000000000) = (-120771209150145607823) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-28033479691) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-120771209150145607823) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-28033479641)) * (16492674416640000000000) = (-120771208934740295173) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-28033479641) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-120771208934740295173) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-120771209150145607823) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (-120771208934740295173) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0325 : ((191567094555 : Int) * (1099511627776) - (206881274001) * (1099511627776)) * (549755813888) = (-7657089723) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (191567094555) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (206881274001) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-7657089723) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((95783547301 : Int) * (1099511627776) - (206881273997) * (549755813888)) * (1099511627776) = (-15314179395) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (95783547301) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (206881273997) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-15314179395) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7657089723) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-15314179395) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-7657089723)) * (68719476736000000000000) = (-528183840096173448489) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-7657089723) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-528183840096173448489) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-15314179395)) * (27487790694400000000000) = (-211273535334876321997) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-15314179395) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-211273535334876321997) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-528183840096173448489) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-211273535334876321997) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0376 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((206881273997 : Int) * (1099511627776) - (209205423765) * (1099511627776)) * (137438953472) = (-290518721) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (206881273997) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (209205423765) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-290518721) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((206881274001 : Int) * (549755813888) - (104602711881) * (1099511627776)) * (1099511627776) = (-2324149761) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (206881274001) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (104602711881) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-2324149761) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-290518721) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-2324149761) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-290518721)) * (1030792151040000000000) = (-1515660523675012477) * (7500000000) * (137438953472) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-290518721) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-1515660523675012477) (1030792151040000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-2324149761)) * (2748779069440000000000) = (-4041761384293504319) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2324149761) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4041761384293504319) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1515660523675012477) (1030792151040000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4041761384293504319) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0429 : ((104602711881 : Int) * (1099511627776) - (198737059855) * (549755813888)) * (1099511627776) = (10468363907) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (104602711881) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (198737059855) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10468363907) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((209205423765 : Int) * (1099511627776) - (198737059849) * (1099511627776)) * (274877906944) = (2617090979) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (209205423765) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (198737059849) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2617090979) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10468363907) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2617090979) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (10468363907)) * (103079215104000000000000) = (841810359099298041617) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10468363907) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (841810359099298041617) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (2617090979)) * (25769803776000000000000) = (210452589955757588849) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2617090979) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (210452589955757588849) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (841810359099298041617) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (210452589955757588849) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((198737059849 : Int) * (1099511627776) - (175927533505) * (1099511627776)) * (137438953472) = (2851190793) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (198737059849) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (175927533505) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2851190793) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((198737059855 : Int) * (68719476736) - (10995470843) * (1099511627776)) * (1099511627776) = (22809526367) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (198737059855) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (10995470843) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (22809526367) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2851190793) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (22809526367) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (2851190793)) * (4294967296000000000000) = (89099712280299603069) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2851190793) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (89099712280299603069) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (22809526367)) * (103079215104000000000000) = (2138393096883440473633) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (22809526367) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2138393096883440473633) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (89099712280299603069) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2138393096883440473633) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((10995470843 : Int) * (1099511627776) - (141347248599) * (68719476736)) * (1099511627776) = (34580284889) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (10995470843) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (141347248599) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (34580284889) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((175927533505 : Int) * (274877906944) - (35336812149) * (1099511627776)) * (1099511627776) = (34580284909) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (175927533505) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (35336812149) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (34580284909) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P07.g q11EdgeS005G027082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (34580284889) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (34580284909) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (34580284889)) * (103079215104000000000000) = (3241901708309169715111) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (34580284889) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3241901708309169715111) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (34580284909)) * (103079215104000000000000) = (3241901710184169715091) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (34580284909) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3241901710184169715091) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P07.g q11EdgeS005G027082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3241901708309169715111) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3241901710184169715091) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((50736497765 : Int) * (34359738368) - (-6187886813) * (1099511627776)) * (1099511627776) = (248748875781) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (50736497765) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-6187886813) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (248748875781) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((50736497857 : Int) * (549755813888) - (-99006189011) * (1099511627776)) * (1099511627776) = (248748875879) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (50736497857) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-99006189011) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (248748875879) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (248748875781) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (248748875879) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (248748875781)) * (68719476736000000000000) = (12098244912644299694257) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (248748875781) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12098244912644299694257) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (248748875879)) * (206158430208000000000000) = (36294734752231994880289) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (248748875879) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (36294734752231994880289) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12098244912644299694257) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (36294734752231994880289) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((225536998689 : Int) * (1099511627776) - (50736497857) * (274877906944)) * (1099511627776) = (851411496899) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (225536998689) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (50736497857) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (851411496899) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((902147994761 : Int) * (1099511627776) - (50736497765) * (1099511627776)) * (274877906944) = (212852874249) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (902147994761) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (50736497765) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (212852874249) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F02.g q11EdgeS005G027082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (851411496899) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (212852874249) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (851411496899)) * (329853488332800000000000) = (55518728146730984131319) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (851411496899) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (55518728146730984131319) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (212852874249)) * (27487790694400000000000) = (4626560679421345607223) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (212852874249) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (4626560679421345607223) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F02.g q11EdgeS005G027082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (55518728146730984131319) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (4626560679421345607223) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((2160439364391 : Int) * (1099511627776) - (902147994761) * (1099511627776)) * (549755813888) = (629145684815) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2160439364391) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (902147994761) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (629145684815) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((2160439364397 : Int) * (274877906944) - (225536998689) * (1099511627776)) * (1099511627776) = (1258291369641) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (2160439364397) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (225536998689) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1258291369641) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F03.g q11EdgeS005G027082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (629145684815) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1258291369641) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (629145684815)) * (54975581388800000000000) = (280495617990268085207) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (629145684815) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (280495617990268085207) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1258291369641)) * (549755813888000000000000) = (2804956179927201816549) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1258291369641) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2804956179927201816549) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F03.g q11EdgeS005G027082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (280495617990268085207) (54975581388800000000000)), (Li2Lean.P0.Q11Data.N3.frac (2804956179927201816549) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0709 : ((3718861649115 : Int) * (1099511627776) - (2160439364397) * (1099511627776)) * (549755813888) = (779211142359) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (3718861649115) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2160439364397) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (779211142359) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((3718861656487 : Int) * (1099511627776) - (2160439364391) * (1099511627776)) * (8589934592) = (12175174157) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (3718861656487) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2160439364391) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12175174157) (8589934592)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F04.g q11EdgeS005G027082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (779211142359) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (12175174157) (8589934592))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (779211142359)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (779211142359) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (12175174157)) * (1) = (0) * (1) * (8589934592) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (12175174157) (8589934592)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F04.g q11EdgeS005G027082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (449085415628617791733760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (449085415628617791733760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((43933515661 : Int) * (449085415628617791733760000000000000000000000000) - (404092853186644477915026564677543413375123637039) * (274877906944)) * (449085415628617791733760000000000000000000000000) = (-332315890970957628273098649087137949202760355789) * (274877906944) * (449085415628617791733760000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (43933515661) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (404092853186644477915026564677543413375123637039) (449085415628617791733760000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-332315890970957628273098649087137949202760355789) (449085415628617791733760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (7185366650057884667740160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (7185366650057884667740160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((175734062657 : Int) * (7185366650057884667740160000000000000000000000000) - (6465485650182935566272536698242667509103161669031) * (1099511627776)) * (7185366650057884667740160000000000000000000000000) = (-5317054254646990284320884025777819944405896044031) * (1099511627776) * (7185366650057884667740160000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (175734062657) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (6465485650182935566272536698242667509103161669031) (7185366650057884667740160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5317054254646990284320884025777819944405896044031) (7185366650057884667740160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082E0.g q11EdgeS005G027082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G027082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F00.g q11EdgeS005G027082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-332315890970957628273098649087137949202760355789) (449085415628617791733760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5317054254646990284320884025777819944405896044031) (7185366650057884667740160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (51539607552000000000000) + (-172371708523) * (1)) * (51539607552000000000000) = (-172371708523) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-172371708523) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-172371708523) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (34359738368000000000000) + (-114914472337) * (1)) * (34359738368000000000000) = (-114914472337) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-114914472337) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-114914472337) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-172371708523) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-114914472337) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-172371708523 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (-172371708523) * (51539607552000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-172371708523) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-172371708523) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-114914472337 : Int) * (1) + (0) * (34359738368000000000000)) * (34359738368000000000000) = (-114914472337) * (34359738368000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-114914472337) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-114914472337) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-172371708523) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-114914472337) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-172371708523 : Int) * (16492674416640000000000) + (-120771209150145607823) * (51539607552000000000000)) * (412316860416000000000000) = (-3019280230132613863759) * (51539607552000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-172371708523) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-120771209150145607823) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3019280230132613863759) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-114914472337 : Int) * (16492674416640000000000) + (-120771208934740295173) * (34359738368000000000000)) * (412316860416000000000000) = (-3019280224747481047369) * (34359738368000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-114914472337) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-120771208934740295173) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3019280224747481047369) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3019280230132613863759) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3019280224747481047369) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-3019280230132613863759 : Int) * (68719476736000000000000) + (-528183840096173448489) * (412316860416000000000000)) * (412316860416000000000000) = (-6188383270709654554693) * (412316860416000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-3019280230132613863759) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-528183840096173448489) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6188383270709654554693) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-3019280224747481047369 : Int) * (27487790694400000000000) + (-211273535334876321997) * (412316860416000000000000)) * (103079215104000000000000) = (-1547095813692656469331) * (412316860416000000000000) * (27487790694400000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-3019280224747481047369) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-211273535334876321997) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1547095813692656469331) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6188383270709654554693) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1547095813692656469331) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-6188383270709654554693 : Int) * (1030792151040000000000) + (-1515660523675012477) * (412316860416000000000000)) * (412316860416000000000000) = (-6794647480179659545493) * (412316860416000000000000) * (1030792151040000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-6188383270709654554693) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1515660523675012477) (1030792151040000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6794647480179659545493) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-1547095813692656469331 : Int) * (2748779069440000000000) + (-4041761384293504319) * (103079215104000000000000)) * (206158430208000000000000) = (-3397323731207325762587) * (103079215104000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-1547095813692656469331) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-4041761384293504319) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3397323731207325762587) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6794647480179659545493) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3397323731207325762587) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-6794647480179659545493 : Int) * (103079215104000000000000) + (841810359099298041617) * (412316860416000000000000)) * (5497558138880000000000) = (-45698747250432898387) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-6794647480179659545493) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (841810359099298041617) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-45698747250432898387) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-3397323731207325762587 : Int) * (25769803776000000000000) + (210452589955757588849) * (206158430208000000000000)) * (41231686041600000000000) = (-342740602312253010359) * (206158430208000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-3397323731207325762587) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (210452589955757588849) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-342740602312253010359) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-45698747250432898387) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (-342740602312253010359) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-45698747250432898387 : Int) * (4294967296000000000000) + (89099712280299603069) * (5497558138880000000000)) * (137438953472000000000000) = (1708722111708764838533) * (5497558138880000000000) * (4294967296000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-45698747250432898387) (5497558138880000000000)) + (Li2Lean.P0.Q11Data.N3.frac (89099712280299603069) (4294967296000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1708722111708764838533) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-342740602312253010359 : Int) * (103079215104000000000000) + (2138393096883440473633) * (41231686041600000000000)) * (206158430208000000000000) = (2563083182205615895471) * (41231686041600000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-342740602312253010359) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2138393096883440473633) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2563083182205615895471) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1708722111708764838533) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2563083182205615895471) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((1708722111708764838533 : Int) * (103079215104000000000000) + (3241901708309169715111) * (137438953472000000000000)) * (412316860416000000000000) = (18093773168362973376043) * (137438953472000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (1708722111708764838533) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3241901708309169715111) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18093773168362973376043) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((2563083182205615895471 : Int) * (103079215104000000000000) + (3241901710184169715091) * (206158430208000000000000)) * (206158430208000000000000) = (9046886602573955325653) * (206158430208000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (2563083182205615895471) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3241901710184169715091) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9046886602573955325653) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P07.g q11EdgeS005G027082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18093773168362973376043) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9046886602573955325653) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (18093773168362973376043)) * (206158430208000000000000) = (18093773168362973376043) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (18093773168362973376043) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18093773168362973376043) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (9046886602573955325653)) * (103079215104000000000000) = (9046886602573955325653) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9046886602573955325653) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9046886602573955325653) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P07.g q11EdgeS005G027082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18093773168362973376043) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9046886602573955325653) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (449085415628617791733760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (344897599202778464051527680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-332315890970957628273098649087137949202760355789 : Int) * (103079215104000000000000) - (9046886602573955325653) * (449085415628617791733760000000000000000000000000)) * (344897599202778464051527680000000000000000000000000) = (-285489008113254990096543159941652758850655744261577) * (449085415628617791733760000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-332315890970957628273098649087137949202760355789) (449085415628617791733760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9046886602573955325653) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-285489008113254990096543159941652758850655744261577) (344897599202778464051527680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (7185366650057884667740160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (689795198405556928103055360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-5317054254646990284320884025777819944405896044031 : Int) * (206158430208000000000000) - (18093773168362973376043) * (7185366650057884667740160000000000000000000000000)) * (689795198405556928103055360000000000000000000000000) = (-570978016018149676847502049090539300409092729211351) * (7185366650057884667740160000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-5317054254646990284320884025777819944405896044031) (7185366650057884667740160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (18093773168362973376043) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-570978016018149676847502049090539300409092729211351) (689795198405556928103055360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082E0.g q11EdgeS005G027082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G027082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F00.g q11EdgeS005G027082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P07.g q11EdgeS005G027082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-285489008113254990096543159941652758850655744261577) (344897599202778464051527680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-570978016018149676847502049090539300409092729211351) (689795198405556928103055360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (68719476736000000000000) + (12098244912644299694257) * (1)) * (68719476736000000000000) = (12098244912644299694257) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (12098244912644299694257) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12098244912644299694257) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (36294734752231994880289) * (1)) * (206158430208000000000000) = (36294734752231994880289) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (36294734752231994880289) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (36294734752231994880289) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12098244912644299694257) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (36294734752231994880289) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((12098244912644299694257 : Int) * (329853488332800000000000) + (55518728146730984131319) * (68719476736000000000000)) * (1649267441664000000000000) = (567951518637118113318763) * (68719476736000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (12098244912644299694257) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (55518728146730984131319) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (567951518637118113318763) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((36294734752231994880289 : Int) * (27487790694400000000000) + (4626560679421345607223) * (206158430208000000000000)) * (412316860416000000000000) = (141987879695784173868923) * (206158430208000000000000) * (27487790694400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (36294734752231994880289) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (4626560679421345607223) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (141987879695784173868923) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F02.g q11EdgeS005G027082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (567951518637118113318763) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (141987879695784173868923) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((567951518637118113318763 : Int) * (54975581388800000000000) + (280495617990268085207) * (1649267441664000000000000)) * (1649267441664000000000000) = (576366387176826155874973) * (1649267441664000000000000) * (54975581388800000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (567951518637118113318763) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (280495617990268085207) (54975581388800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (576366387176826155874973) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((141987879695784173868923 : Int) * (549755813888000000000000) + (2804956179927201816549) * (412316860416000000000000)) * (1649267441664000000000000) = (576366387322918300925339) * (412316860416000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (141987879695784173868923) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2804956179927201816549) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (576366387322918300925339) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F02.g q11EdgeS005G027082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F03.g q11EdgeS005G027082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (576366387176826155874973) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (576366387322918300925339) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((576366387176826155874973 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (576366387176826155874973) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (576366387176826155874973) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (576366387176826155874973) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((576366387322918300925339 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (576366387322918300925339) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (576366387322918300925339) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (576366387322918300925339) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F02.g q11EdgeS005G027082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F03.g q11EdgeS005G027082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F04.g q11EdgeS005G027082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (576366387176826155874973) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (576366387322918300925339) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (344897599202778464051527680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (5518361587244455424824442880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-285489008113254990096543159941652758850655744261577 : Int) * (1649267441664000000000000) - (576366387322918300925339) * (344897599202778464051527680000000000000000000000000)) * (5518361587244455424824442880000000000000000000000000) = (-6496315562816203334162958208433220716707380335919607) * (344897599202778464051527680000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-285489008113254990096543159941652758850655744261577) (344897599202778464051527680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (576366387322918300925339) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6496315562816203334162958208433220716707380335919607) (5518361587244455424824442880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (689795198405556928103055360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (1839453862414818474941480960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-570978016018149676847502049090539300409092729211351 : Int) * (1649267441664000000000000) - (576366387176826155874973) * (689795198405556928103055360000000000000000000000000)) * (1839453862414818474941480960000000000000000000000000) = (-2165438520220168106888423717531123184026296838443811) * (689795198405556928103055360000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-570978016018149676847502049090539300409092729211351) (689795198405556928103055360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (576366387176826155874973) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2165438520220168106888423717531123184026296838443811) (1839453862414818474941480960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082E0.g q11EdgeS005G027082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G027082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F00.g q11EdgeS005G027082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P07.g q11EdgeS005G027082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F02.g q11EdgeS005G027082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F03.g q11EdgeS005G027082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F04.g q11EdgeS005G027082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6496315562816203334162958208433220716707380335919607) (5518361587244455424824442880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2165438520220168106888423717531123184026296838443811) (1839453862414818474941480960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-323212136027) * (51539607552000000000000)) * (51539607552000000000000) = (19612582446691083314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-323212136027) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (19612582446691083314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (549755813888) - (-161606068053) * (103079215104000000000000)) * (103079215104000000000000) = (39225164900872969454039) * (103079215104000000000000) * (549755813888) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-161606068053) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (39225164900872969454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G027082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19612582446691083314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (39225164900872969454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (19612582446691083314171)) * (25769803776000000000000) = (19612582446691083314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (19612582446691083314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19612582446691083314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (39225164900872969454039)) * (51539607552000000000000) = (39225164900872969454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (39225164900872969454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (39225164900872969454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G027082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19612582446691083314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (39225164900872969454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (5518361587244455424824442880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (5518361587244455424824442880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-6496315562816203334162958208433220716707380335919607 : Int) * (51539607552000000000000) - (39225164900872969454039) * (5518361587244455424824442880000000000000000000000000)) * (5518361587244455424824442880000000000000000000000000) = (-10696165998695340347104505785494402327397653773419607) * (5518361587244455424824442880000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-6496315562816203334162958208433220716707380335919607) (5518361587244455424824442880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (39225164900872969454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-10696165998695340347104505785494402327397653773419607) (5518361587244455424824442880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (1839453862414818474941480960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (5518361587244455424824442880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-2165438520220168106888423717531123184026296838443811 : Int) * (25769803776000000000000) - (19612582446691083314171) * (1839453862414818474941480960000000000000000000000000)) * (5518361587244455424824442880000000000000000000000000) = (-10696165995737598777709544273664318300127249890331433) * (1839453862414818474941480960000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-2165438520220168106888423717531123184026296838443811) (1839453862414818474941480960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (19612582446691083314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-10696165995737598777709544273664318300127249890331433) (5518361587244455424824442880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082E0.g q11EdgeS005G027082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G027082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F00.g q11EdgeS005G027082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P07.g q11EdgeS005G027082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F02.g q11EdgeS005G027082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F03.g q11EdgeS005G027082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F04.g q11EdgeS005G027082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G027082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-10696165998695340347104505785494402327397653773419607) (5518361587244455424824442880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-10696165995737598777709544273664318300127249890331433) (5518361587244455424824442880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G027082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-10696165998695340347104505785494402327397653773419607) (5518361587244455424824442880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-10696165995737598777709544273664318300127249890331433) (5518361587244455424824442880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G027082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082E0.g q11EdgeS005G027082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G027082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F00.g q11EdgeS005G027082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P07.g q11EdgeS005G027082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F02.g q11EdgeS005G027082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F03.g q11EdgeS005G027082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F04.g q11EdgeS005G027082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G027082FS48.v))) q11EdgeS005G027082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082E0.g q11EdgeS005G027082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G027082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F00.g q11EdgeS005G027082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P00.g q11EdgeS005G027082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P01.g q11EdgeS005G027082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P02.g q11EdgeS005G027082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P03.g q11EdgeS005G027082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P04.g q11EdgeS005G027082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P05.g q11EdgeS005G027082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P06.g q11EdgeS005G027082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082P07.g q11EdgeS005G027082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F01.g q11EdgeS005G027082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F02.g q11EdgeS005G027082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F03.g q11EdgeS005G027082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G027082F04.g q11EdgeS005G027082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G027082FS48.v))) = q11EdgeS005G027082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G027082DCore_exact : q11DIcore q11EdgeS005G027082Xp q11EdgeS005G027082Yp q11EdgeS005G027082PE q11EdgeS005G027082FE q11EdgeS005G027082E0 q11EdgeS005G027082E2 q11LiteralS005G027082FS48 = q11EdgeS005G027082D := by
  refine q11DICore082_exact q11EdgeS005G027082Xp q11EdgeS005G027082Yp q11EdgeS005G027082PE q11EdgeS005G027082FE q11EdgeS005G027082E0 q11EdgeS005G027082E2 q11LiteralS005G027082FS48 q11EdgeGlobals082L11 q11EdgeS005G027082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G027082Xp = N3.frac (-2017528320476100000) (2740999851248887889) := by simp only [q11EdgeS005G027082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G027082Yp = N3.frac (-513188965935995326581) (548199970249777577800) := by simp only [q11EdgeS005G027082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G027082FS48.c0 = N3.frac (-400379871385309845916723087065895292360768242659685276250766574339386768174857413380602548707533370110143498490247939400908963436127326672158168770561537822940031854099811855339698007603098415106667510442527213422191909042683244308968733031239749899457361050914845739332179206474374625508455506038039798520748039480998051246849689209488036825015054513267724158536898302088264084686333841963681868814856747548489019063561275753469997108228325273958395281267459480054654011567048306537001101552282409351101360706221019127394084589764232096950221163444545551447891937888555421066113372587922441719259070645201412814481261790407683278141165998946859370942541545169039147744456062516210990230337077075267894042314419757018930567838713503587816068858980026764744690209280249488293098351067671030660006346846102111090347851132033217927774471801711940280306368574702939130891723497035788273919) (1046243022358496395071516806273100585178109246763748433900753016595416090034240874858188484225488065014415440113151374443065685193250791990351737563957927022137631685727348464924393210617535478574764942681646468938126155921373157483715145517154529007692110759163342686356323411817540656757338043912571046447250079183383081998520800515364097538590055292695899521943713251343115830662435176541087261855747476249624731222628313845589370328281298146183991565672291818228949751383858533508416418124128358872699869860686232869656777890786653444950576412074849947953855453145007447524504845149729209944560858838686879007902344460152236275138194693406797510312231067469606787308636966301164947792833836291274849226915013828550720375268148092250002997907928011556951939177454856796133345237451069766411175189992964754635804386180469909361109522752469352672855611057970835148916276502964211726081) := by simp only [q11LiteralS005G027082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G027082FS48.c1 = N3.frac (-628328011313694672117045866192162523967778877657208190417931750368201031605884822849984804814732770166642508621132390594287837309165797841990924589004709814389412664801594089923391549034890672958373532836570634724758434283108271562392840718955170443769625293065905799384536768482776319248931595953164633582453789125252429354008773016393177764256086064731859573532774133393014946806286264164375739709307563493137290484316432161664074945806773626424750542248184080940316148709941839581138949657920130609643479688905568149052703277791750401312115128049837805024489317443237523860163107141448869861951709440096958738817545964393109135262474256169533004643770060637531818091020091773045184253572478088536425860340901374050310329607066891688916150357523420264127736830292137538704146356296912376522084887924284800334558690843328612645598979318190786035482685267851640402458552681344300935843038712984346333009) (2867751968654825504690850669322024391222544215970800988961856796716450483877671900609660430452946342809782558698379953947656417820496496127272852766456533267723613093427432386703031705570499135557175191895494487049320910298000882941218163936350296399151657456255973396766973972090505015126851068752996146347615654714168251496901355589939457726883890610130996876151048803290886009669590563972333842813255346261914638967985992475334051141661069646622066393876355654968051928860618306460651288403735057214800518460721045393681451210077598969177929373149604980723379065483997848202957413907838123827977024322012327584703122836103183898308721364185391118666016370003830072304289620597903789036641406239096377173328504436600623868746454729532969659634664497789307162459942196453760972372771873508181036495459413582551514304418522798162182635828107493374023248378355552143548494489880478096083538712984346333009) := by simp only [q11LiteralS005G027082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G027082FS48.s0 = N3.frac (966602514182186437832908665568732761589368649290839922299663098584699178345830352288910361849091984526594089342866735715457543212447664905284570098264326930536895960475008458078638277692001804989128267970739534212824983351029636550667183480813461879016235925382397286638454159817482055440483155061376280466781014395387462219932560311132200776774460230071221274326161321150471120214134949656151036649272539206379295155073197480657416997482259195021710450286620547813089489311942100317643922315863977141159511331273220989287133713594584182910156243824647053024923835427911016691880025042785198377559146259081850731726437914380360242023194178116466502271771072205137436854748785613132112542162283604352906714868371857726021392552529161976239203465600041183356607199195166137887074291011855685605870648393184348852337388398685626666981640819759151742461731297456362922308396956336000000000) (1046243022358496395071516806273100585178109246763748433900753016595416090034240874858188484225488065014415440113151374443065685193250791990351737563957927022137631685727348464924393210617535478574764942681646468938126155921373157483715145517154529007692110759163342686356323411817540656757338043912571046447250079183383081998520800515364097538590055292695899521943713251343115830662435176541087261855747476249624731222628313845589370328281298146183991565672291818228949751383858533508416418124128358872699869860686232869656777890786653444950576412074849947953855453145007447524504845149729209944560858838686879007902344460152236275138194693406797510312231067469606787308636966301164947792833836291274849226915013828550720375268148092250002997907928011556951939177454856796133345237451069766411175189992964754635804386180469909361109522752469352672855611057970835148916276502964211726081) := by simp only [q11LiteralS005G027082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G027082FS48.s1 = N3.frac (-2798071704571240051353315175530788742468393281637612968324438587068725000591058904314913089349722916749449490976627378056086719649864703243977098983368827820322841397166685203825892229128471413097863214440059690670369776046833530827831285602279227353637690847640811178283790029712448444411840924471364299944233847787128226849348547902623015865311686452710008308816973925583999888633967300789499314612228355166068308856243845076378155200278753650649227306380882972524941403530328352316755074667327136074393375565372355882279714944627822520068228298654878473775929564125823230336389226517769013787418596939806291351271887935272897956840521029452311280956446320936738883601552401047982316704741004787320237218926357605867628472145036131065915547726696705319284065604468772449614845081500515210633814940722286771091098665028149289843644004730863672607027980245345171730090120529603475711192752469177000000000) (2867751968654825504690850669322024391222544215970800988961856796716450483877671900609660430452946342809782558698379953947656417820496496127272852766456533267723613093427432386703031705570499135557175191895494487049320910298000882941218163936350296399151657456255973396766973972090505015126851068752996146347615654714168251496901355589939457726883890610130996876151048803290886009669590563972333842813255346261914638967985992475334051141661069646622066393876355654968051928860618306460651288403735057214800518460721045393681451210077598969177929373149604980723379065483997848202957413907838123827977024322012327584703122836103183898308721364185391118666016370003830072304289620597903789036641406239096377173328504436600623868746454729532969659634664497789307162459942196453760972372771873508181036495459413582551514304418522798162182635828107493374023248378355552143548494489880478096083538712984346333009) := by simp only [q11LiteralS005G027082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G027082FS48.v.lo = N3.frac (-161606068053) (549755813888) := by simp only [q11LiteralS005G027082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G027082FS48.v.hi = N3.frac (-323212136027) (1099511627776) := by simp only [q11LiteralS005G027082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G027082FS48.d.lo = N3.frac (47868405853) (549755813888) := by simp only [q11LiteralS005G027082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G027082FS48.d.hi = N3.frac (2991775393) (34359738368) := by simp only [q11LiteralS005G027082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G027082P00.g.lo = N3.frac (74572133111) (1099511627776) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G027082P00.g.hi = N3.frac (74572133113) (1099511627776) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G027082P00.l.lo = N3.frac (-847671317497) (2199023255552) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G027082P00.l.hi = N3.frac (-847671317495) (2199023255552) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G027082P00.a.lo = N3.frac (-272797203259) (1099511627776) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G027082P00.a.hi = N3.frac (-272797203257) (1099511627776) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G027082PE.getD 0 dflt).g.lo = q11EdgeS005G027082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G027082PE.getD 0 dflt).g.lo = N3.frac (74572133111) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G027082PE.getD 0 dflt).g.hi = q11EdgeS005G027082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G027082PE.getD 0 dflt).g.hi = N3.frac (74572133113) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G027082PE.getD 0 dflt).l.lo = q11EdgeS005G027082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G027082PE.getD 0 dflt).l.lo = N3.frac (-847671317497) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G027082PE.getD 0 dflt).l.hi = q11EdgeS005G027082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G027082PE.getD 0 dflt).l.hi = N3.frac (-847671317495) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G027082PE.getD 0 dflt).a.lo = q11EdgeS005G027082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G027082PE.getD 0 dflt).a.lo = N3.frac (-272797203259) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G027082PE.getD 0 dflt).a.hi = q11EdgeS005G027082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G027082PE.getD 0 dflt).a.hi = N3.frac (-272797203257) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-2017528320476100000 : Int) * 1 < (0 : Int) * 2740999851248887889 := by decide +kernel
  have hBridge38 : q11EdgeS005G027082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-2017528320476100000 : Int) * (-847671317495 : Int) * (188360075511277411834007650304 : Int) = (53443777796920321020605296875 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) = N3.frac (53443777796920321020605296875) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-2017528320476100000 : Int) * (-847671317497 : Int) * (188360075511277411834007650304 : Int) = (53443777797046416540635053125 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) = N3.frac (53443777797046416540635053125) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (548199970249777577800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-513188965935995326581 : Int) * 1 < (0 : Int) * 548199970249777577800 := by decide +kernel
  have hBridge52 : q11EdgeS005G027082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-513188965935995326581 : Int) * (-272797203257 : Int) * (602752241636087717868824480972800 : Int) = (139996514649691366357919151874317 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi) = N3.frac (139996514649691366357919151874317) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-513188965935995326581 : Int) * (-272797203259 : Int) * (602752241636087717868824480972800 : Int) = (139996514650717744289791142527479 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo) = N3.frac (139996514650717744289791142527479) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((53443777796920321020605296875 : Int) * 602752241636087717868824480972800 + (139996514649691366357919151874317 : Int) * 188360075511277411834007650304) * (602752241636087717868824480972800 : Int) = (311016603599836393623856101874317 : Int) * 188360075511277411834007650304 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) = N3.frac (311016603599836393623856101874317) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((53443777797046416540635053125 : Int) * 602752241636087717868824480972800 + (139996514650717744289791142527479 : Int) * 188360075511277411834007650304) * (602752241636087717868824480972800 : Int) = (311016603601266277219823312527479 : Int) * 188360075511277411834007650304 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) = N3.frac (311016603601266277219823312527479) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G027082P01.g.lo = N3.frac (61910596343) (549755813888) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G027082P01.g.hi = N3.frac (123821192689) (1099511627776) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G027082P01.l.lo = N3.frac (-179775370457) (549755813888) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G027082P01.l.hi = N3.frac (-359550740913) (1099511627776) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G027082P01.a.lo = N3.frac (-458443926841) (1099511627776) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G027082P01.a.hi = N3.frac (-458443926839) (1099511627776) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G027082PE.getD 1 dflt).g.lo = q11EdgeS005G027082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G027082PE.getD 1 dflt).g.lo = N3.frac (61910596343) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G027082PE.getD 1 dflt).g.hi = q11EdgeS005G027082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G027082PE.getD 1 dflt).g.hi = N3.frac (123821192689) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G027082PE.getD 1 dflt).l.lo = q11EdgeS005G027082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G027082PE.getD 1 dflt).l.lo = N3.frac (-179775370457) (549755813888) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G027082PE.getD 1 dflt).l.hi = q11EdgeS005G027082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G027082PE.getD 1 dflt).l.hi = N3.frac (-359550740913) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G027082PE.getD 1 dflt).a.lo = q11EdgeS005G027082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G027082PE.getD 1 dflt).a.lo = N3.frac (-458443926841) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G027082PE.getD 1 dflt).a.hi = q11EdgeS005G027082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G027082PE.getD 1 dflt).a.hi = N3.frac (-458443926839) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-2017528320476100000 : Int) * (-359550740913 : Int) * (94180037755638705917003825152 : Int) = (22668868826254445747146228125 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) = N3.frac (22668868826254445747146228125) (94180037755638705917003825152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2017528320476100000 : Int) * (-179775370457 : Int) * (47090018877819352958501912576 : Int) = (11334434413158746753580553125 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge100 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) = N3.frac (11334434413158746753580553125) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-513188965935995326581 : Int) * (-458443926839 : Int) * (602752241636087717868824480972800 : Int) = (235268364754143504655745876007459 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi) = N3.frac (235268364754143504655745876007459) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-513188965935995326581 : Int) * (-458443926841 : Int) * (602752241636087717868824480972800 : Int) = (235268364755169882587617866660621 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo) = N3.frac (235268364755169882587617866660621) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((22668868826254445747146228125 : Int) * 602752241636087717868824480972800 + (235268364754143504655745876007459 : Int) * 94180037755638705917003825152) * (602752241636087717868824480972800 : Int) = (380349125242171957437481736007459 : Int) * 94180037755638705917003825152 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) = N3.frac (380349125242171957437481736007459) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((11334434413158746753580553125 : Int) * 602752241636087717868824480972800 + (235268364755169882587617866660621 : Int) * 47090018877819352958501912576) * (602752241636087717868824480972800 : Int) = (380349125243601841033448946660621 : Int) * 47090018877819352958501912576 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) = N3.frac (380349125243601841033448946660621) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G027082P02.g.lo = N3.frac (163533614911) (1099511627776) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G027082P02.g.hi = N3.frac (81766807457) (549755813888) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G027082P02.l.lo = N3.frac (-546044240653) (2199023255552) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G027082P02.l.hi = N3.frac (-273022120325) (1099511627776) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G027082P02.a.lo = N3.frac (-9689214497) (17179869184) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G027082P02.a.hi = N3.frac (-310054863903) (549755813888) := by simp only [q11EdgeS005G027082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G027082PE.getD 2 dflt).g.lo = q11EdgeS005G027082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G027082PE.getD 2 dflt).g.lo = N3.frac (163533614911) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G027082PE.getD 2 dflt).g.hi = q11EdgeS005G027082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G027082PE.getD 2 dflt).g.hi = N3.frac (81766807457) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G027082PE.getD 2 dflt).l.lo = q11EdgeS005G027082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G027082PE.getD 2 dflt).l.lo = N3.frac (-546044240653) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G027082PE.getD 2 dflt).l.hi = q11EdgeS005G027082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G027082PE.getD 2 dflt).l.hi = N3.frac (-273022120325) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G027082PE.getD 2 dflt).a.lo = q11EdgeS005G027082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G027082PE.getD 2 dflt).a.lo = N3.frac (-9689214497) (17179869184) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G027082PE.getD 2 dflt).a.hi = q11EdgeS005G027082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G027082PE.getD 2 dflt).a.hi = N3.frac (-310054863903) (549755813888) := hBridge137.trans hBridge126
  have hInt139 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-2017528320476100000 : Int) * (-273022120325 : Int) * (94180037755638705917003825152 : Int) = (17213433121003779233960390625 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) = N3.frac (17213433121003779233960390625) (94180037755638705917003825152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-2017528320476100000 : Int) * (-546044240653 : Int) * (188360075511277411834007650304 : Int) = (34426866242196701747965415625 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) = N3.frac (34426866242196701747965415625) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-513188965935995326581 : Int) * (-310054863903 : Int) * (301376120818043858934412240486400 : Int) = (159116734989806333991915993305643 : Int) * 548199970249777577800 * 549755813888 := by decide +kernel
  have hBridge153 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi) = N3.frac (159116734989806333991915993305643) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (9418003775563870591700382515200 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-513188965935995326581 : Int) * (-9689214497 : Int) * (9418003775563870591700382515200 : Int) = (4972397968447485092432874644757 : Int) * 548199970249777577800 * 17179869184 := by decide +kernel
  have hBridge158 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo) = N3.frac (4972397968447485092432874644757) (9418003775563870591700382515200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((17213433121003779233960390625 : Int) * 301376120818043858934412240486400 + (159116734989806333991915993305643 : Int) * 94180037755638705917003825152) * (301376120818043858934412240486400 : Int) = (214199720977018427540589243305643 : Int) * 94180037755638705917003825152 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) = N3.frac (214199720977018427540589243305643) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (9418003775563870591700382515200 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (9418003775563870591700382515200 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((34426866242196701747965415625 : Int) * 9418003775563870591700382515200 + (4972397968447485092432874644757 : Int) * 188360075511277411834007650304) * (9418003775563870591700382515200 : Int) = (6693741280557320179831145426007 : Int) * 188360075511277411834007650304 * 9418003775563870591700382515200 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) = N3.frac (6693741280557320179831145426007) (9418003775563870591700382515200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G027082P03.g.lo = N3.frac (191567094555) (1099511627776) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G027082P03.g.hi = N3.frac (95783547301) (549755813888) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G027082P03.l.lo = N3.frac (-348348242225) (2199023255552) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G027082P03.l.hi = N3.frac (-348348242063) (2199023255552) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G027082P03.a.lo = N3.frac (-378275496663) (549755813888) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G027082P03.a.hi = N3.frac (-189137748331) (274877906944) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G027082PE.getD 3 dflt).g.lo = q11EdgeS005G027082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G027082PE.getD 3 dflt).g.lo = N3.frac (191567094555) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G027082PE.getD 3 dflt).g.hi = q11EdgeS005G027082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G027082PE.getD 3 dflt).g.hi = N3.frac (95783547301) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G027082PE.getD 3 dflt).l.lo = q11EdgeS005G027082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G027082PE.getD 3 dflt).l.lo = N3.frac (-348348242225) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G027082PE.getD 3 dflt).l.hi = q11EdgeS005G027082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G027082PE.getD 3 dflt).l.hi = N3.frac (-348348242063) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G027082PE.getD 3 dflt).a.lo = q11EdgeS005G027082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G027082PE.getD 3 dflt).a.lo = N3.frac (-378275496663) (549755813888) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G027082PE.getD 3 dflt).a.hi = q11EdgeS005G027082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G027082PE.getD 3 dflt).a.hi = N3.frac (-189137748331) (274877906944) := hBridge185.trans hBridge174
  have hInt187 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-2017528320476100000 : Int) * (-348348242063 : Int) * (188360075511277411834007650304 : Int) = (21962576367192697568943571875 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) = N3.frac (21962576367192697568943571875) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-2017528320476100000 : Int) * (-348348242225 : Int) * (188360075511277411834007650304 : Int) = (21962576377406434691353828125 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) = N3.frac (21962576377406434691353828125) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-513188965935995326581 : Int) * (-189137748331 : Int) * (150688060409021929467206120243200 : Int) = (97063405485448415932869332686311 : Int) * 548199970249777577800 * 274877906944 := by decide +kernel
  have hBridge201 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi) = N3.frac (97063405485448415932869332686311) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-513188965935995326581 : Int) * (-378275496663 : Int) * (301376120818043858934412240486400 : Int) = (194126810971410020831674660699203 : Int) * 548199970249777577800 * 549755813888 := by decide +kernel
  have hBridge206 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo) = N3.frac (194126810971410020831674660699203) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((21962576367192697568943571875 : Int) * 150688060409021929467206120243200 + (97063405485448415932869332686311 : Int) * 188360075511277411834007650304) * (150688060409021929467206120243200 : Int) = (114633466579202573988024190186311 : Int) * 188360075511277411834007650304 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) = N3.frac (114633466579202573988024190186311) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((21962576377406434691353828125 : Int) * 301376120818043858934412240486400 + (194126810971410020831674660699203 : Int) * 188360075511277411834007650304) * (301376120818043858934412240486400 : Int) = (229266933175260316337840785699203 : Int) * 188360075511277411834007650304 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) = N3.frac (229266933175260316337840785699203) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G027082P04.g.lo = N3.frac (206881273997) (1099511627776) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G027082P04.g.hi = N3.frac (206881274001) (1099511627776) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G027082P04.l.lo = N3.frac (-141065555659) (2199023255552) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G027082P04.l.hi = N3.frac (-141065555657) (2199023255552) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G027082P04.a.lo = N3.frac (-869952761273) (1099511627776) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G027082P04.a.hi = N3.frac (-434976380635) (549755813888) := by simp only [q11EdgeS005G027082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G027082PE.getD 4 dflt).g.lo = q11EdgeS005G027082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G027082PE.getD 4 dflt).g.lo = N3.frac (206881273997) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G027082PE.getD 4 dflt).g.hi = q11EdgeS005G027082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G027082PE.getD 4 dflt).g.hi = N3.frac (206881274001) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G027082PE.getD 4 dflt).l.lo = q11EdgeS005G027082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G027082PE.getD 4 dflt).l.lo = N3.frac (-141065555659) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G027082PE.getD 4 dflt).l.hi = q11EdgeS005G027082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G027082PE.getD 4 dflt).l.hi = N3.frac (-141065555657) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G027082PE.getD 4 dflt).a.lo = q11EdgeS005G027082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G027082PE.getD 4 dflt).a.lo = N3.frac (-869952761273) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G027082PE.getD 4 dflt).a.hi = q11EdgeS005G027082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G027082PE.getD 4 dflt).a.hi = N3.frac (-434976380635) (549755813888) := hBridge233.trans hBridge222
  have hInt235 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-2017528320476100000 : Int) * (-141065555657 : Int) * (188360075511277411834007650304 : Int) = (8893867299427969290259303125 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) = N3.frac (8893867299427969290259303125) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-2017528320476100000 : Int) * (-141065555659 : Int) * (188360075511277411834007650304 : Int) = (8893867299554064810289059375 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) = N3.frac (8893867299554064810289059375) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-513188965935995326581 : Int) * (-434976380635 : Int) * (60275224163608771786882448097280 : Int) = (44645015796931510444495637831787 : Int) * 548199970249777577800 * 549755813888 := by decide +kernel
  have hBridge249 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi) = N3.frac (44645015796931510444495637831787) (60275224163608771786882448097280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-513188965935995326581 : Int) * (-869952761273 : Int) * (602752241636087717868824480972800 : Int) = (446450157970854671342764364297613 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo) = N3.frac (446450157970854671342764364297613) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((8893867299427969290259303125 : Int) * 60275224163608771786882448097280 + (44645015796931510444495637831787 : Int) * 188360075511277411834007650304) * (60275224163608771786882448097280 : Int) = (47491053332748460617378614831787 : Int) * 188360075511277411834007650304 * 60275224163608771786882448097280 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) = N3.frac (47491053332748460617378614831787) (60275224163608771786882448097280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((8893867299554064810289059375 : Int) * 602752241636087717868824480972800 + (446450157970854671342764364297613 : Int) * 188360075511277411834007650304) * (602752241636087717868824480972800 : Int) = (474910533329427678735689354297613 : Int) * 188360075511277411834007650304 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) = N3.frac (474910533329427678735689354297613) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G027082P05.g.lo = N3.frac (104602711881) (549755813888) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G027082P05.g.hi = N3.frac (209205423765) (1099511627776) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G027082P05.l.lo = N3.frac (66109455545) (2199023255552) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G027082P05.l.hi = N3.frac (66109455547) (2199023255552) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G027082P05.a.lo = N3.frac (-240955552397) (274877906944) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G027082P05.a.hi = N3.frac (-481911104793) (549755813888) := by simp only [q11EdgeS005G027082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G027082PE.getD 5 dflt).g.lo = q11EdgeS005G027082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G027082PE.getD 5 dflt).g.lo = N3.frac (104602711881) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G027082PE.getD 5 dflt).g.hi = q11EdgeS005G027082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G027082PE.getD 5 dflt).g.hi = N3.frac (209205423765) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G027082PE.getD 5 dflt).l.lo = q11EdgeS005G027082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G027082PE.getD 5 dflt).l.lo = N3.frac (66109455545) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G027082PE.getD 5 dflt).l.hi = q11EdgeS005G027082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G027082PE.getD 5 dflt).l.hi = N3.frac (66109455547) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G027082PE.getD 5 dflt).a.lo = q11EdgeS005G027082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G027082PE.getD 5 dflt).a.lo = N3.frac (-240955552397) (274877906944) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G027082PE.getD 5 dflt).a.hi = q11EdgeS005G027082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G027082PE.getD 5 dflt).a.hi = N3.frac (-481911104793) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-2017528320476100000 : Int) * (66109455547 : Int) * (188360075511277411834007650304 : Int) = (-4168053088041509463310209375 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) = N3.frac (-4168053088041509463310209375) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-2017528320476100000 : Int) * (66109455545 : Int) * (188360075511277411834007650304 : Int) = (-4168053087915413943280453125 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) = N3.frac (-4168053087915413943280453125) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-513188965935995326581 : Int) * (-481911104793 : Int) * (301376120818043858934412240486400 : Int) = (247311461541792751158734549402733 : Int) * 548199970249777577800 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi) = N3.frac (247311461541792751158734549402733) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-513188965935995326581 : Int) * (-240955552397 : Int) * (150688060409021929467206120243200 : Int) = (123655730771152970062335272364657 : Int) * 548199970249777577800 * 274877906944 := by decide +kernel
  have hBridge302 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo) = N3.frac (123655730771152970062335272364657) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-4168053088041509463310209375 : Int) * 301376120818043858934412240486400 + (247311461541792751158734549402733 : Int) * 188360075511277411834007650304) * (301376120818043858934412240486400 : Int) = (240642576600926336017438214402733 : Int) * 188360075511277411834007650304 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) = N3.frac (240642576600926336017438214402733) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-4168053087915413943280453125 : Int) * 150688060409021929467206120243200 + (123655730771152970062335272364657 : Int) * 188360075511277411834007650304) * (150688060409021929467206120243200 : Int) = (120321288300820638907710909864657 : Int) * 188360075511277411834007650304 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) = N3.frac (120321288300820638907710909864657) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G027082P06.g.lo = N3.frac (198737059849) (1099511627776) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G027082P06.g.hi = N3.frac (198737059855) (1099511627776) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G027082P06.l.lo = N3.frac (267639637743) (2199023255552) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G027082P06.l.hi = N3.frac (133819818875) (1099511627776) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G027082P06.a.lo = N3.frac (-520870590143) (549755813888) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G027082P06.a.hi = N3.frac (-260435295071) (274877906944) := by simp only [q11EdgeS005G027082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G027082PE.getD 6 dflt).g.lo = q11EdgeS005G027082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G027082PE.getD 6 dflt).g.lo = N3.frac (198737059849) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G027082PE.getD 6 dflt).g.hi = q11EdgeS005G027082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G027082PE.getD 6 dflt).g.hi = N3.frac (198737059855) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G027082PE.getD 6 dflt).l.lo = q11EdgeS005G027082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G027082PE.getD 6 dflt).l.lo = N3.frac (267639637743) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G027082PE.getD 6 dflt).l.hi = q11EdgeS005G027082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G027082PE.getD 6 dflt).l.hi = N3.frac (133819818875) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G027082PE.getD 6 dflt).a.lo = q11EdgeS005G027082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G027082PE.getD 6 dflt).a.lo = N3.frac (-520870590143) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G027082PE.getD 6 dflt).a.hi = q11EdgeS005G027082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G027082PE.getD 6 dflt).a.hi = N3.frac (-260435295071) (274877906944) := hBridge329.trans hBridge318
  have hInt331 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-2017528320476100000 : Int) * (133819818875 : Int) * (94180037755638705917003825152 : Int) = (-8437039825665457992699609375 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge335 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) = N3.frac (-8437039825665457992699609375) (94180037755638705917003825152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-2017528320476100000 : Int) * (267639637743 : Int) * (188360075511277411834007650304 : Int) = (-16874079650889581665295071875 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) = N3.frac (-16874079650889581665295071875) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-513188965935995326581 : Int) * (-260435295071 : Int) * (150688060409021929467206120243200 : Int) = (133652519770722310578199744582251 : Int) * 548199970249777577800 * 274877906944 := by decide +kernel
  have hBridge345 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi) = N3.frac (133652519770722310578199744582251) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-513188965935995326581 : Int) * (-520870590143 : Int) * (301376120818043858934412240486400 : Int) = (267305039541957810122335484491083 : Int) * 548199970249777577800 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo) = N3.frac (267305039541957810122335484491083) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-8437039825665457992699609375 : Int) * 150688060409021929467206120243200 + (133652519770722310578199744582251 : Int) * 94180037755638705917003825152) * (150688060409021929467206120243200 : Int) = (120153256049657577789880369582251 : Int) * 94180037755638705917003825152 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) = N3.frac (120153256049657577789880369582251) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-16874079650889581665295071875 : Int) * 301376120818043858934412240486400 + (267305039541957810122335484491083 : Int) * 188360075511277411834007650304) * (301376120818043858934412240486400 : Int) = (240306512100534479457863369491083 : Int) * 188360075511277411834007650304 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) = N3.frac (240306512100534479457863369491083) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G027082P07.g.lo = N3.frac (10995470843) (68719476736) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G027082P07.g.hi = N3.frac (175927533505) (1099511627776) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G027082P07.l.lo = N3.frac (57590495357) (274877906944) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G027082P07.l.hi = N3.frac (460723962883) (2199023255552) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G027082P07.a.lo = N3.frac (-1106843929073) (1099511627776) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G027082P07.a.hi = N3.frac (-1106843929071) (1099511627776) := by simp only [q11EdgeS005G027082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G027082PE.getD 7 dflt).g.lo = q11EdgeS005G027082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G027082PE.getD 7 dflt).g.lo = N3.frac (10995470843) (68719476736) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G027082PE.getD 7 dflt).g.hi = q11EdgeS005G027082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G027082PE.getD 7 dflt).g.hi = N3.frac (175927533505) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G027082PE.getD 7 dflt).l.lo = q11EdgeS005G027082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G027082PE.getD 7 dflt).l.lo = N3.frac (57590495357) (274877906944) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G027082PE.getD 7 dflt).l.hi = q11EdgeS005G027082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G027082PE.getD 7 dflt).l.hi = N3.frac (460723962883) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G027082PE.getD 7 dflt).a.lo = q11EdgeS005G027082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G027082PE.getD 7 dflt).a.lo = N3.frac (-1106843929073) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G027082PE.getD 7 dflt).a.hi = q11EdgeS005G027082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G027082PE.getD 7 dflt).a.hi = N3.frac (-1106843929071) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-2017528320476100000 : Int) * (460723962883 : Int) * (188360075511277411834007650304 : Int) = (-29047613844951000790268634375 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) = N3.frac (-29047613844951000790268634375) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-2017528320476100000 : Int) * (57590495357 : Int) * (23545009438909676479250956288 : Int) = (-3630951730406088908733365625 : Int) * 2740999851248887889 * 274877906944 := by decide +kernel
  have hBridge388 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) = N3.frac (-3630951730406088908733365625) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-513188965935995326581 : Int) * (-1106843929071 : Int) * (602752241636087717868824480972800 : Int) = (568020091412480646380007844936251 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi) = N3.frac (568020091412480646380007844936251) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-513188965935995326581 : Int) * (-1106843929073 : Int) * (602752241636087717868824480972800 : Int) = (568020091413507024311879835589413 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo) = N3.frac (568020091413507024311879835589413) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-29047613844951000790268634375 : Int) * 602752241636087717868824480972800 + (568020091412480646380007844936251 : Int) * 188360075511277411834007650304) * (602752241636087717868824480972800 : Int) = (475067727108637443851148214936251 : Int) * 188360075511277411834007650304 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)) = N3.frac (475067727108637443851148214936251) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-3630951730406088908733365625 : Int) * 602752241636087717868824480972800 + (568020091413507024311879835589413 : Int) * 23545009438909676479250956288) * (602752241636087717868824480972800 : Int) = (475067727115111148248305675589413 : Int) * 23545009438909676479250956288 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)) = N3.frac (475067727115111148248305675589413) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G027082P08.g.lo = N3.frac (35336812149) (274877906944) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G027082P08.g.hi = N3.frac (141347248599) (1099511627776) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G027082P08.l.lo = N3.frac (40262831443) (137438953472) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G027082P08.l.hi = N3.frac (322102651545) (1099511627776) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G027082P08.a.lo = N3.frac (-580845667999) (549755813888) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G027082P08.a.hi = N3.frac (-290422833999) (274877906944) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G027082PE.getD 8 dflt).g.lo = q11EdgeS005G027082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G027082PE.getD 8 dflt).g.lo = N3.frac (35336812149) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G027082PE.getD 8 dflt).g.hi = q11EdgeS005G027082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G027082PE.getD 8 dflt).g.hi = N3.frac (141347248599) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G027082PE.getD 8 dflt).l.lo = q11EdgeS005G027082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G027082PE.getD 8 dflt).l.lo = N3.frac (40262831443) (137438953472) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G027082PE.getD 8 dflt).l.hi = q11EdgeS005G027082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G027082PE.getD 8 dflt).l.hi = N3.frac (322102651545) (1099511627776) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G027082PE.getD 8 dflt).a.lo = q11EdgeS005G027082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G027082PE.getD 8 dflt).a.lo = N3.frac (-580845667999) (549755813888) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G027082PE.getD 8 dflt).a.hi = q11EdgeS005G027082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G027082PE.getD 8 dflt).a.hi = N3.frac (-290422833999) (274877906944) := hBridge425.trans hBridge414
  have hInt427 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-2017528320476100000 : Int) * (322102651545 : Int) * (94180037755638705917003825152 : Int) = (-20307850674765072712517953125 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge431 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) = N3.frac (-20307850674765072712517953125) (94180037755638705917003825152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-2017528320476100000 : Int) * (40262831443 : Int) * (11772504719454838239625478144 : Int) = (-2538481334337753119062884375 : Int) * 2740999851248887889 * 137438953472 := by decide +kernel
  have hBridge436 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) = N3.frac (-2538481334337753119062884375) (11772504719454838239625478144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-513188965935995326581 : Int) * (-290422833999 : Int) * (150688060409021929467206120243200 : Int) = (149041793864148036390473555227419 : Int) * 548199970249777577800 * 274877906944 := by decide +kernel
  have hBridge441 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi) = N3.frac (149041793864148036390473555227419) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-513188965935995326581 : Int) * (-580845667999 : Int) * (301376120818043858934412240486400 : Int) = (298083587728809261746883105781419 : Int) * 548199970249777577800 * 549755813888 := by decide +kernel
  have hBridge446 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo) = N3.frac (298083587728809261746883105781419) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-20307850674765072712517953125 : Int) * 150688060409021929467206120243200 + (149041793864148036390473555227419 : Int) * 94180037755638705917003825152) * (150688060409021929467206120243200 : Int) = (116549232784523920050444830227419 : Int) * 94180037755638705917003825152 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi)) = N3.frac (116549232784523920050444830227419) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-2538481334337753119062884375 : Int) * 301376120818043858934412240486400 + (298083587728809261746883105781419 : Int) * 11772504719454838239625478144) * (301376120818043858934412240486400 : Int) = (233098465569762781898873265781419 : Int) * 11772504719454838239625478144 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo)) = N3.frac (233098465569762781898873265781419) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G027082F00.g.lo = N3.frac (-99006189011) (549755813888) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G027082F00.g.hi = N3.frac (-6187886813) (34359738368) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G027082F00.l.lo = N3.frac (-70225950443) (549755813888) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G027082F00.l.hi = N3.frac (-8778243805) (68719476736) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G027082F00.a.lo = N3.frac (796091174523) (1099511627776) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G027082F00.a.hi = N3.frac (796091174525) (1099511627776) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G027082FE.getD 0 dflt).g.lo = q11EdgeS005G027082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G027082FE.getD 0 dflt).g.lo = N3.frac (-99006189011) (549755813888) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G027082FE.getD 0 dflt).g.hi = q11EdgeS005G027082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G027082FE.getD 0 dflt).g.hi = N3.frac (-6187886813) (34359738368) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G027082FE.getD 0 dflt).l.lo = q11EdgeS005G027082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G027082FE.getD 0 dflt).l.lo = N3.frac (-70225950443) (549755813888) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G027082FE.getD 0 dflt).l.hi = q11EdgeS005G027082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G027082FE.getD 0 dflt).l.hi = N3.frac (-8778243805) (68719476736) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G027082FE.getD 0 dflt).a.lo = q11EdgeS005G027082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G027082FE.getD 0 dflt).a.lo = N3.frac (796091174523) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G027082FE.getD 0 dflt).a.hi = q11EdgeS005G027082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G027082FE.getD 0 dflt).a.hi = N3.frac (796091174525) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (5886252359727419119812739072 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-2017528320476100000 : Int) * (-8778243805 : Int) * (5886252359727419119812739072 : Int) = (553448608769730608611265625 : Int) * 2740999851248887889 * 68719476736 := by decide +kernel
  have hBridge479 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) = N3.frac (553448608769730608611265625) (5886252359727419119812739072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-2017528320476100000 : Int) * (-70225950443 : Int) * (47090018877819352958501912576 : Int) = (4427588870346988148934759375 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge484 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) = N3.frac (4427588870346988148934759375) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (24110089665443508714752979238912 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-513188965935995326581 : Int) * (796091174525 : Int) * (24110089665443508714752979238912 : Int) = (-16341808265810269420511169701961 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi) = N3.frac (-16341808265810269420511169701961) (24110089665443508714752979238912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-513188965935995326581 : Int) * (796091174523 : Int) * (602752241636087717868824480972800 : Int) = (-408545206644230357580907251895863 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo) = N3.frac (-408545206644230357580907251895863) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (5886252359727419119812739072 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (24110089665443508714752979238912 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (24110089665443508714752979238912 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((553448608769730608611265625 : Int) * 24110089665443508714752979238912 + (-16341808265810269420511169701961 : Int) * 5886252359727419119812739072) * (24110089665443508714752979238912 : Int) = (-14074882764289452847639425701961 : Int) * 5886252359727419119812739072 * 24110089665443508714752979238912 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)) = N3.frac (-14074882764289452847639425701961) (24110089665443508714752979238912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((4427588870346988148934759375 : Int) * 602752241636087717868824480972800 + (-408545206644230357580907251895863 : Int) * 47090018877819352958501912576) * (602752241636087717868824480972800 : Int) = (-351872069103788909274542331895863 : Int) * 47090018877819352958501912576 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)) = N3.frac (-351872069103788909274542331895863) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G027082F01.g.lo = N3.frac (50736497765) (1099511627776) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G027082F01.g.hi = N3.frac (50736497857) (1099511627776) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G027082F01.l.lo = N3.frac (148239178369) (274877906944) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G027082F01.l.hi = N3.frac (1185913427065) (2199023255552) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G027082F01.a.lo = N3.frac (10103080221) (8589934592) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G027082F01.a.hi = N3.frac (646597134145) (549755813888) := by simp only [q11EdgeS005G027082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G027082FE.getD 1 dflt).g.lo = q11EdgeS005G027082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G027082FE.getD 1 dflt).g.lo = N3.frac (50736497765) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G027082FE.getD 1 dflt).g.hi = q11EdgeS005G027082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G027082FE.getD 1 dflt).g.hi = N3.frac (50736497857) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G027082FE.getD 1 dflt).l.lo = q11EdgeS005G027082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G027082FE.getD 1 dflt).l.lo = N3.frac (148239178369) (274877906944) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G027082FE.getD 1 dflt).l.hi = q11EdgeS005G027082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G027082FE.getD 1 dflt).l.hi = N3.frac (1185913427065) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G027082FE.getD 1 dflt).a.lo = q11EdgeS005G027082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G027082FE.getD 1 dflt).a.lo = N3.frac (10103080221) (8589934592) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G027082FE.getD 1 dflt).a.hi = q11EdgeS005G027082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G027082FE.getD 1 dflt).a.hi = N3.frac (646597134145) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-2017528320476100000 : Int) * (1185913427065 : Int) * (188360075511277411834007650304 : Int) = (-74769185148015792607051453125 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) = N3.frac (-74769185148015792607051453125) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-2017528320476100000 : Int) * (148239178369 : Int) * (23545009438909676479250956288 : Int) = (-9346148142611424465671278125 : Int) * 2740999851248887889 * 274877906944 := by decide +kernel
  have hBridge532 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) = N3.frac (-9346148142611424465671278125) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-513188965935995326581 : Int) * (646597134145 : Int) * (60275224163608771786882448097280 : Int) = (-66365302929810121133077588241649 : Int) * 548199970249777577800 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi) = N3.frac (-66365302929810121133077588241649) (60275224163608771786882448097280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (4709001887781935295850191257600 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-513188965935995326581 : Int) * (10103080221 : Int) * (4709001887781935295850191257600 : Int) = (-5184789291383397135928936654401 : Int) * 548199970249777577800 * 8589934592 := by decide +kernel
  have hBridge542 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo) = N3.frac (-5184789291383397135928936654401) (4709001887781935295850191257600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-74769185148015792607051453125 : Int) * 60275224163608771786882448097280 + (-66365302929810121133077588241649 : Int) * 188360075511277411834007650304) * (60275224163608771786882448097280 : Int) = (-90291442177175174767334053241649 : Int) * 188360075511277411834007650304 * 60275224163608771786882448097280 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) = N3.frac (-90291442177175174767334053241649) (60275224163608771786882448097280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (4709001887781935295850191257600 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (4709001887781935295850191257600 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-9346148142611424465671278125 : Int) * 4709001887781935295850191257600 + (-5184789291383397135928936654401 : Int) * 23545009438909676479250956288) * (4709001887781935295850191257600 : Int) = (-7054018919905682029063192279401 : Int) * 23545009438909676479250956288 * 4709001887781935295850191257600 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) = N3.frac (-7054018919905682029063192279401) (4709001887781935295850191257600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G027082F02.g.lo = N3.frac (225536998689) (274877906944) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G027082F02.g.hi = N3.frac (902147994761) (1099511627776) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G027082F02.l.lo = N3.frac (1078074215677) (1099511627776) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G027082F02.l.hi = N3.frac (539037107839) (549755813888) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G027082F02.a.lo = N3.frac (726164021973) (549755813888) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G027082F02.a.hi = N3.frac (363082010987) (274877906944) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G027082FE.getD 2 dflt).g.lo = q11EdgeS005G027082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G027082FE.getD 2 dflt).g.lo = N3.frac (225536998689) (274877906944) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G027082FE.getD 2 dflt).g.hi = q11EdgeS005G027082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G027082FE.getD 2 dflt).g.hi = N3.frac (902147994761) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G027082FE.getD 2 dflt).l.lo = q11EdgeS005G027082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G027082FE.getD 2 dflt).l.lo = N3.frac (1078074215677) (1099511627776) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G027082FE.getD 2 dflt).l.hi = q11EdgeS005G027082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G027082FE.getD 2 dflt).l.hi = N3.frac (539037107839) (549755813888) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G027082FE.getD 2 dflt).a.lo = q11EdgeS005G027082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G027082FE.getD 2 dflt).a.lo = N3.frac (726164021973) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G027082FE.getD 2 dflt).a.hi = q11EdgeS005G027082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G027082FE.getD 2 dflt).a.hi = N3.frac (363082010987) (274877906944) := hBridge569.trans hBridge558
  have hInt571 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-2017528320476100000 : Int) * (539037107839 : Int) * (47090018877819352958501912576 : Int) = (-33985082214147252110067121875 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge575 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) = N3.frac (-33985082214147252110067121875) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-2017528320476100000 : Int) * (1078074215677 : Int) * (94180037755638705917003825152 : Int) = (-67970164428231456460119365625 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge580 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) = N3.frac (-67970164428231456460119365625) (94180037755638705917003825152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-513188965935995326581 : Int) * (363082010987 : Int) * (150688060409021929467206120243200 : Int) = (-186329681768380223904463295145447 : Int) * 548199970249777577800 * 274877906944 := by decide +kernel
  have hBridge585 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi) = N3.frac (-186329681768380223904463295145447) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-513188965935995326581 : Int) * (726164021973 : Int) * (301376120818043858934412240486400 : Int) = (-372659363536247258842990594964313 : Int) * 548199970249777577800 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo) = N3.frac (-372659363536247258842990594964313) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-33985082214147252110067121875 : Int) * 150688060409021929467206120243200 + (-186329681768380223904463295145447 : Int) * 47090018877819352958501912576) * (150688060409021929467206120243200 : Int) = (-295081944853651430656678085145447 : Int) * 47090018877819352958501912576 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)) = N3.frac (-295081944853651430656678085145447) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-67970164428231456460119365625 : Int) * 301376120818043858934412240486400 + (-372659363536247258842990594964313 : Int) * 94180037755638705917003825152) * (301376120818043858934412240486400 : Int) = (-590163889706587919515372564964313 : Int) * 94180037755638705917003825152 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)) = N3.frac (-590163889706587919515372564964313) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G027082F03.g.lo = N3.frac (2160439364391) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G027082F03.g.hi = N3.frac (2160439364397) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G027082F03.l.lo = N3.frac (355374406525) (274877906944) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G027082F03.l.hi = N3.frac (1421497626101) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G027082F03.a.lo = N3.frac (1527027095111) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G027082F03.a.hi = N3.frac (1527027095113) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G027082FE.getD 3 dflt).g.lo = q11EdgeS005G027082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G027082FE.getD 3 dflt).g.lo = N3.frac (2160439364391) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G027082FE.getD 3 dflt).g.hi = q11EdgeS005G027082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G027082FE.getD 3 dflt).g.hi = N3.frac (2160439364397) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G027082FE.getD 3 dflt).l.lo = q11EdgeS005G027082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G027082FE.getD 3 dflt).l.lo = N3.frac (355374406525) (274877906944) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G027082FE.getD 3 dflt).l.hi = q11EdgeS005G027082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G027082FE.getD 3 dflt).l.hi = N3.frac (1421497626101) (1099511627776) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G027082FE.getD 3 dflt).a.lo = q11EdgeS005G027082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G027082FE.getD 3 dflt).a.lo = N3.frac (1527027095111) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G027082FE.getD 3 dflt).a.hi = q11EdgeS005G027082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G027082FE.getD 3 dflt).a.hi = N3.frac (1527027095113) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-2017528320476100000 : Int) * (1421497626101 : Int) * (94180037755638705917003825152 : Int) = (-89622241192134803128333940625 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge623 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) = N3.frac (-89622241192134803128333940625) (94180037755638705917003825152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-2017528320476100000 : Int) * (355374406525 : Int) * (23545009438909676479250956288 : Int) = (-22405560298017938842079765625 : Int) * 2740999851248887889 * 274877906944 := by decide +kernel
  have hBridge628 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) = N3.frac (-22405560298017938842079765625) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-513188965935995326581 : Int) * (1527027095113 : Int) * (602752241636087717868824480972800 : Int) = (-783653455897287252633328184098653 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi) = N3.frac (-783653455897287252633328184098653) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-513188965935995326581 : Int) * (1527027095111 : Int) * (602752241636087717868824480972800 : Int) = (-783653455896260874701456193445491 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo) = N3.frac (-783653455896260874701456193445491) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-89622241192134803128333940625 : Int) * 602752241636087717868824480972800 + (-783653455897287252633328184098653 : Int) * 94180037755638705917003825152) * (602752241636087717868824480972800 : Int) = (-1357235799526949992654665404098653 : Int) * 94180037755638705917003825152 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)) = N3.frac (-1357235799526949992654665404098653) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-22405560298017938842079765625 : Int) * 602752241636087717868824480972800 + (-783653455896260874701456193445491 : Int) * 23545009438909676479250956288) * (602752241636087717868824480972800 : Int) = (-1357235799525520109058698193445491 : Int) * 23545009438909676479250956288 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)) = N3.frac (-1357235799525520109058698193445491) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G027082F04.g.lo = N3.frac (3718861649115) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G027082F04.g.hi = N3.frac (3718861656487) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G027082F04.l.lo = N3.frac (1685102431575) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G027082F04.l.hi = N3.frac (1685102433183) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G027082F04.a.lo = N3.frac (1570012636187) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G027082F04.a.hi = N3.frac (1570012636189) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G027082FE.getD 4 dflt).g.lo = q11EdgeS005G027082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G027082FE.getD 4 dflt).g.lo = N3.frac (3718861649115) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G027082FE.getD 4 dflt).g.hi = q11EdgeS005G027082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G027082FE.getD 4 dflt).g.hi = N3.frac (3718861656487) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G027082FE.getD 4 dflt).l.lo = q11EdgeS005G027082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G027082FE.getD 4 dflt).l.lo = N3.frac (1685102431575) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G027082FE.getD 4 dflt).l.hi = q11EdgeS005G027082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G027082FE.getD 4 dflt).l.hi = N3.frac (1685102433183) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G027082FE.getD 4 dflt).a.lo = q11EdgeS005G027082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G027082FE.getD 4 dflt).a.lo = N3.frac (1570012636187) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G027082FE.getD 4 dflt).a.hi = q11EdgeS005G027082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G027082FE.getD 4 dflt).a.hi = N3.frac (1570012636189) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-2017528320476100000 : Int) * (1685102433183 : Int) * (94180037755638705917003825152 : Int) = (-106241933807808984718700821875 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.hi) = N3.frac (-106241933807808984718700821875) (94180037755638705917003825152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-2017528320476100000 : Int) * (1685102431575 : Int) * (94180037755638705917003825152 : Int) = (-106241933706428186614776796875 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.lo) = N3.frac (-106241933706428186614776796875) (94180037755638705917003825152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-513188965935995326581 : Int) * (1570012636189 : Int) * (602752241636087717868824480972800 : Int) = (-805713161272278944531019794239809 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.hi) = N3.frac (-805713161272278944531019794239809) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-513188965935995326581 : Int) * (1570012636187 : Int) * (602752241636087717868824480972800 : Int) = (-805713161271252566599147803586647 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.lo) = N3.frac (-805713161271252566599147803586647) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-106241933807808984718700821875 : Int) * 602752241636087717868824480972800 + (-805713161272278944531019794239809 : Int) * 94180037755638705917003825152) * (602752241636087717868824480972800 : Int) = (-1485661537642256446730705054239809 : Int) * 94180037755638705917003825152 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.hi)) = N3.frac (-1485661537642256446730705054239809) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (94180037755638705917003825152 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-106241933706428186614776796875 : Int) * 602752241636087717868824480972800 + (-805713161271252566599147803586647 : Int) * 94180037755638705917003825152) * (602752241636087717868824480972800 : Int) = (-1485661536992392960933719303586647 : Int) * 94180037755638705917003825152 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.lo)) = N3.frac (-1485661536992392960933719303586647) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G027082E0.g.lo = N3.frac (-37768200327) (1099511627776) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G027082E0.g.hi = N3.frac (-9442050081) (274877906944) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G027082E0.l.lo = N3.frac (-898779088599) (2199023255552) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G027082E0.l.hi = N3.frac (-898779088597) (2199023255552) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G027082E0.a.lo = N3.frac (137663631045) (1099511627776) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G027082E0.a.hi = N3.frac (137663631047) (1099511627776) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-2017528320476100000 : Int) * (-898779088597 : Int) * (188360075511277411834007650304 : Int) = (56666008284254540347532240625 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) = N3.frac (56666008284254540347532240625) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-2017528320476100000 : Int) * (-898779088599 : Int) * (188360075511277411834007650304 : Int) = (56666008284380635867561996875 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) = N3.frac (56666008284380635867561996875) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-513188965935995326581 : Int) * (137663631047 : Int) * (602752241636087717868824480972800 : Int) = (-70647456464004311655163055960307 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi) = N3.frac (-70647456464004311655163055960307) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (120550448327217543573764896194560 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-513188965935995326581 : Int) * (137663631045 : Int) * (120550448327217543573764896194560 : Int) = (-14129491292595586744658213061429 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo) = N3.frac (-14129491292595586744658213061429) (120550448327217543573764896194560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((56666008284254540347532240625 : Int) * 602752241636087717868824480972800 + (-70647456464004311655163055960307 : Int) * 188360075511277411834007650304) * (602752241636087717868824480972800 : Int) = (110683770045610217456940114039693 : Int) * 188360075511277411834007650304 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)) = N3.frac (110683770045610217456940114039693) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (120550448327217543573764896194560 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (120550448327217543573764896194560 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((56666008284380635867561996875 : Int) * 120550448327217543573764896194560 + (-14129491292595586744658213061429 : Int) * 188360075511277411834007650304) * (120550448327217543573764896194560 : Int) = (22136754009408020210581464938571 : Int) * 188360075511277411834007650304 * 120550448327217543573764896194560 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)) = N3.frac (22136754009408020210581464938571) (120550448327217543573764896194560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G027082E2.g.lo = N3.frac (-8758668077) (34359738368) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G027082E2.g.hi = N3.frac (-280277378459) (1099511627776) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G027082E2.l.lo = N3.frac (1553978089737) (2199023255552) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G027082E2.l.hi = N3.frac (1553978089739) (2199023255552) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G027082E2.a.lo = N3.frac (-1362898033601) (1099511627776) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G027082E2.a.hi = N3.frac (-1362898033599) (1099511627776) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-2017528320476100000 : Int) * (1553978089739 : Int) * (188360075511277411834007650304 : Int) = (-97974837670243214906398059375 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.hi) = N3.frac (-97974837670243214906398059375) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-2017528320476100000 : Int) * (1553978089737 : Int) * (188360075511277411834007650304 : Int) = (-97974837670117119386368303125 : Int) * 2740999851248887889 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.lo) = N3.frac (-97974837670117119386368303125) (188360075511277411834007650304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-513188965935995326581 : Int) * (-1362898033599 : Int) * (602752241636087717868824480972800 : Int) = (699424232538872225090098715795019 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.hi) = N3.frac (699424232538872225090098715795019) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-513188965935995326581 : Int) * (-1362898033601 : Int) * (602752241636087717868824480972800 : Int) = (699424232539898603021970706448181 : Int) * 548199970249777577800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.lo) = N3.frac (699424232539898603021970706448181) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-97974837670243214906398059375 : Int) * 602752241636087717868824480972800 + (699424232538872225090098715795019 : Int) * 188360075511277411834007650304) * (602752241636087717868824480972800 : Int) = (385904751994093937389624925795019 : Int) * 188360075511277411834007650304 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.hi)) = N3.frac (385904751994093937389624925795019) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (188360075511277411834007650304 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-97974837670117119386368303125 : Int) * 602752241636087717868824480972800 + (699424232539898603021970706448181 : Int) * 188360075511277411834007650304) * (602752241636087717868824480972800 : Int) = (385904751995523820985592136448181 : Int) * 188360075511277411834007650304 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.lo)) = N3.frac (385904751995523820985592136448181) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (4709001887781935295850191257600 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((311016603599836393623856101874317 : Int) * 602752241636087717868824480972800 - (380349125243601841033448946660621 : Int) * 602752241636087717868824480972800) * (4709001887781935295850191257600 : Int) = (-541660325341917557887444099893 : Int) * 602752241636087717868824480972800 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))) = N3.frac (-541660325341917557887444099893) (4709001887781935295850191257600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (30137612081804385893441224048640 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((311016603601266277219823312527479 : Int) * 602752241636087717868824480972800 - (380349125242171957437481736007459 : Int) * 602752241636087717868824480972800) * (30137612081804385893441224048640 : Int) = (-3466626082045284010882921173999 : Int) * 602752241636087717868824480972800 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))) = N3.frac (-3466626082045284010882921173999) (30137612081804385893441224048640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (4709001887781935295850191257600 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (147156308993185477995318476800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-541660325341917557887444099893 : Int) * (147156308993185477995318476800000000000000 : Int) = (-1263874092464474301737369566417 : Int) * 93750000000 * 4709001887781935295850191257600 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)))) = N3.frac (-1263874092464474301737369566417) (147156308993185477995318476800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (30137612081804385893441224048640 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (941800377556387059170038251520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-3466626082045284010882921173999 : Int) * (941800377556387059170038251520000000000000 : Int) = (-8088794191438996025393482739331 : Int) * 93750000000 * 30137612081804385893441224048640 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)))) = N3.frac (-8088794191438996025393482739331) (941800377556387059170038251520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (147156308993185477995318476800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (147156308993185477995318476800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 147156308993185477995318476800000000000000 + (-1263874092464474301737369566417 : Int) * 1) * (147156308993185477995318476800000000000000 : Int) = (-1263874092464474301737369566417 : Int) * 1 * 147156308993185477995318476800000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) = N3.frac (-1263874092464474301737369566417) (147156308993185477995318476800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (941800377556387059170038251520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (941800377556387059170038251520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 941800377556387059170038251520000000000000 + (-8088794191438996025393482739331 : Int) * 1) * (941800377556387059170038251520000000000000 : Int) = (-8088794191438996025393482739331 : Int) * 1 * 941800377556387059170038251520000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) = N3.frac (-8088794191438996025393482739331) (941800377556387059170038251520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (9418003775563870591700382515200 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((380349125242171957437481736007459 : Int) * 9418003775563870591700382515200 - (6693741280557320179831145426007 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (-48050316713496534071711571256989 : Int) * 602752241636087717868824480972800 * 9418003775563870591700382515200 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))) = N3.frac (-48050316713496534071711571256989) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (120550448327217543573764896194560 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((380349125243601841033448946660621 : Int) * 301376120818043858934412240486400 - (214199720977018427540589243305643 : Int) * 602752241636087717868824480972800) * (120550448327217543573764896194560 : Int) = (-9610063342087002809545907990133 : Int) * 602752241636087717868824480972800 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))) = N3.frac (-9610063342087002809545907990133) (120550448327217543573764896194560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-48050316713496534071711571256989 : Int) * (1 : Int) = (0 : Int) * 1 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (120550448327217543573764896194560 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-9610063342087002809545907990133 : Int) * (1 : Int) = (0 : Int) * 1 * 120550448327217543573764896194560 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (147156308993185477995318476800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (147156308993185477995318476800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-1263874092464474301737369566417 : Int) * 1 + (0 : Int) * 147156308993185477995318476800000000000000) * (147156308993185477995318476800000000000000 : Int) = (-1263874092464474301737369566417 : Int) * 147156308993185477995318476800000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) = N3.frac (-1263874092464474301737369566417) (147156308993185477995318476800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (941800377556387059170038251520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (941800377556387059170038251520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-8088794191438996025393482739331 : Int) * 1 + (0 : Int) * 941800377556387059170038251520000000000000) * (941800377556387059170038251520000000000000 : Int) = (-8088794191438996025393482739331 : Int) * 941800377556387059170038251520000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) = N3.frac (-8088794191438996025393482739331) (941800377556387059170038251520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (7534403020451096473360306012160 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((214199720977018427540589243305643 : Int) * 301376120818043858934412240486400 - (229266933175260316337840785699203 : Int) * 301376120818043858934412240486400) * (7534403020451096473360306012160 : Int) = (-376680304956047219931288559839 : Int) * 301376120818043858934412240486400 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))) = N3.frac (-376680304956047219931288559839) (7534403020451096473360306012160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (9418003775563870591700382515200 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((6693741280557320179831145426007 : Int) * 150688060409021929467206120243200 - (114633466579202573988024190186311 : Int) * 9418003775563870591700382515200) * (150688060409021929467206120243200 : Int) = (-7533606090285451110725863370199 : Int) * 9418003775563870591700382515200 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))) = N3.frac (-7533606090285451110725863370199) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (7534403020451096473360306012160 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (37672015102255482366801530060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-376680304956047219931288559839 : Int) * (37672015102255482366801530060800000000000 : Int) = (-540926259054364639449750158329920191089 : Int) * 15000000000 * 7534403020451096473360306012160 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)))) = N3.frac (-540926259054364639449750158329920191089) (37672015102255482366801530060800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (753440302045109647336030601216000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-7533606090285451110725863370199 : Int) * (753440302045109647336030601216000000000000 : Int) = (-10818525168399211495014629117992655251449 : Int) * 15000000000 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)))) = N3.frac (-10818525168399211495014629117992655251449) (753440302045109647336030601216000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (147156308993185477995318476800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (37672015102255482366801530060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (4709001887781935295850191257600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-1263874092464474301737369566417 : Int) * 37672015102255482366801530060800000000000 + (-540926259054364639449750158329920191089 : Int) * 147156308993185477995318476800000000000000) * (4709001887781935295850191257600000000000000 : Int) = (-67615782422239550890081947446835850011469 : Int) * 147156308993185477995318476800000000000000 * 37672015102255482366801530060800000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) = N3.frac (-67615782422239550890081947446835850011469) (4709001887781935295850191257600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (941800377556387059170038251520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (753440302045109647336030601216000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (3767201510225548236680153006080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-8088794191438996025393482739331 : Int) * 753440302045109647336030601216000000000000 + (-10818525168399211495014629117992655251449 : Int) * 941800377556387059170038251520000000000000) * (3767201510225548236680153006080000000000000 : Int) = (-54092625874351234240829129691537207214569 : Int) * 941800377556387059170038251520000000000000 * 753440302045109647336030601216000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) = N3.frac (-54092625874351234240829129691537207214569) (3767201510225548236680153006080000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((114633466579202573988024190186311 : Int) * 602752241636087717868824480972800 - (474910533329427678735689354297613 : Int) * 150688060409021929467206120243200) * (602752241636087717868824480972800 : Int) = (-16376667012617382783592593552369 : Int) * 150688060409021929467206120243200 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))) = N3.frac (-16376667012617382783592593552369) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (75344030204510964733603060121600 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((229266933175260316337840785699203 : Int) * 60275224163608771786882448097280 - (47491053332748460617378614831787 : Int) * 301376120818043858934412240486400) * (75344030204510964733603060121600 : Int) = (-2047083372120496687263072114933 : Int) * 301376120818043858934412240486400 * 60275224163608771786882448097280 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))) = N3.frac (-2047083372120496687263072114933) (75344030204510964733603060121600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-16376667012617382783592593552369 : Int) * (75344030204510964733603060121600000000000000 : Int) = (-1129657766020221705419252070353902165883067 : Int) * 375000000000 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)))) = N3.frac (-1129657766020221705419252070353902165883067) (75344030204510964733603060121600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (75344030204510964733603060121600 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (9418003775563870591700382515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-2047083372120496687263072114933 : Int) * (9418003775563870591700382515200000000000000 : Int) = (-141207220445107477321277240401982878940519 : Int) * 375000000000 * 75344030204510964733603060121600 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)))) = N3.frac (-141207220445107477321277240401982878940519) (9418003775563870591700382515200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (4709001887781935295850191257600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-67615782422239550890081947446835850011469 : Int) * 75344030204510964733603060121600000000000000 + (-1129657766020221705419252070353902165883067 : Int) * 4709001887781935295850191257600000000000000) * (75344030204510964733603060121600000000000000 : Int) = (-2211510284776054519660563229503275766066571 : Int) * 4709001887781935295850191257600000000000000 * 75344030204510964733603060121600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) = N3.frac (-2211510284776054519660563229503275766066571) (75344030204510964733603060121600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (3767201510225548236680153006080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (9418003775563870591700382515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-54092625874351234240829129691537207214569 : Int) * 9418003775563870591700382515200000000000000 + (-141207220445107477321277240401982878940519 : Int) * 3767201510225548236680153006080000000000000) * (18836007551127741183400765030400000000000000 : Int) = (-552877570261971125846700129261651793953883 : Int) * 3767201510225548236680153006080000000000000 * 9418003775563870591700382515200000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) = N3.frac (-552877570261971125846700129261651793953883) (18836007551127741183400765030400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((47491053332748460617378614831787 : Int) * 150688060409021929467206120243200 - (120321288300820638907710909864657 : Int) * 60275224163608771786882448097280) * (301376120818043858934412240486400 : Int) = (-3187309937898974728528745570379 : Int) * 60275224163608771786882448097280 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))) = N3.frac (-3187309937898974728528745570379) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((474910533329427678735689354297613 : Int) * 301376120818043858934412240486400 - (240642576600926336017438214402733 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (-6374619872424993299187074507853 : Int) * 602752241636087717868824480972800 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))) = N3.frac (-6374619872424993299187074507853) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (753440302045109647336030601216000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-3187309937898974728528745570379 : Int) * (753440302045109647336030601216000000000000 : Int) = (-5542821053507404931692927101703208954741 : Int) * 7500000000 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)))) = N3.frac (-5542821053507404931692927101703208954741) (753440302045109647336030601216000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (1506880604090219294672061202432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-6374619872424993299187074507853 : Int) * (1506880604090219294672061202432000000000000 : Int) = (-11085642101149144845340730551411538623987 : Int) * 7500000000 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)))) = N3.frac (-11085642101149144845340730551411538623987) (1506880604090219294672061202432000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (753440302045109647336030601216000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-2211510284776054519660563229503275766066571 : Int) * 753440302045109647336030601216000000000000 + (-5542821053507404931692927101703208954741 : Int) * 75344030204510964733603060121600000000000000) * (75344030204510964733603060121600000000000000 : Int) = (-2765792390126795012829855939673596661540671 : Int) * 75344030204510964733603060121600000000000000 * 753440302045109647336030601216000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))))) = N3.frac (-2765792390126795012829855939673596661540671) (75344030204510964733603060121600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (1506880604090219294672061202432000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-552877570261971125846700129261651793953883 : Int) * 1506880604090219294672061202432000000000000 + (-11085642101149144845340730551411538623987 : Int) * 18836007551127741183400765030400000000000000) * (37672015102255482366801530060800000000000000 : Int) = (-1382896193052670872826918522308592053507441 : Int) * 18836007551127741183400765030400000000000000 * 1506880604090219294672061202432000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))))) = N3.frac (-1382896193052670872826918522308592053507441) (37672015102255482366801530060800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (6027522416360877178688244809728 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((240642576600926336017438214402733 : Int) * 301376120818043858934412240486400 - (240306512100534479457863369491083 : Int) * 301376120818043858934412240486400) * (6027522416360877178688244809728 : Int) = (6721290007837131191496898233 : Int) * 301376120818043858934412240486400 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo))) = N3.frac (6721290007837131191496898233) (6027522416360877178688244809728) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (75344030204510964733603060121600 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((120321288300820638907710909864657 : Int) * 150688060409021929467206120243200 - (120153256049657577789880369582251 : Int) * 150688060409021929467206120243200) * (75344030204510964733603060121600 : Int) = (84016125581530558915270141203 : Int) * 150688060409021929467206120243200 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi))) = N3.frac (84016125581530558915270141203) (75344030204510964733603060121600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (6027522416360877178688244809728 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (188360075511277411834007650304000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (6721290007837131191496898233 : Int) * (188360075511277411834007650304000000000000 : Int) = (180163509961171851874504492172992098241 : Int) * 93750000000 * 6027522416360877178688244809728 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)))) = N3.frac (180163509961171851874504492172992098241) (188360075511277411834007650304000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (75344030204510964733603060121600 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (2354500943890967647925095628800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (84016125581530558915270141203 : Int) * (2354500943890967647925095628800000000000000 : Int) = (2252043887476597900442353174358490093931 : Int) * 93750000000 * 75344030204510964733603060121600 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)))) = N3.frac (2252043887476597900442353174358490093931) (2354500943890967647925095628800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (188360075511277411834007650304000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-2765792390126795012829855939673596661540671 : Int) * 188360075511277411834007650304000000000000 + (180163509961171851874504492172992098241 : Int) * 75344030204510964733603060121600000000000000) * (75344030204510964733603060121600000000000000 : Int) = (-2693726986142326272080054142804399822244271 : Int) * 75344030204510964733603060121600000000000000 * 188360075511277411834007650304000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo))))) = N3.frac (-2693726986142326272080054142804399822244271) (75344030204510964733603060121600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (2354500943890967647925095628800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (7534403020451096473360306012160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-1382896193052670872826918522308592053507441 : Int) * 2354500943890967647925095628800000000000000 + (2252043887476597900442353174358490093931 : Int) * 37672015102255482366801530060800000000000000) * (7534403020451096473360306012160000000000000 : Int) = (-269372698170609061283968174303771242400909 : Int) * 37672015102255482366801530060800000000000000 * 2354500943890967647925095628800000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi))))) = N3.frac (-269372698170609061283968174303771242400909) (7534403020451096473360306012160000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((120153256049657577789880369582251 : Int) * 602752241636087717868824480972800 - (475067727115111148248305675589413 : Int) * 150688060409021929467206120243200) * (602752241636087717868824480972800 : Int) = (5545297083519162911215802739591 : Int) * 150688060409021929467206120243200 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo))) = N3.frac (5545297083519162911215802739591) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (120550448327217543573764896194560 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((240306512100534479457863369491083 : Int) * 602752241636087717868824480972800 - (475067727108637443851148214936251 : Int) * 301376120818043858934412240486400) * (120550448327217543573764896194560 : Int) = (1109059418486303012915704809183 : Int) * 301376120818043858934412240486400 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi))) = N3.frac (1109059418486303012915704809183) (120550448327217543573764896194560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (5545297083519162911215802739591 : Int) * (18836007551127741183400765030400000000000000 : Int) = (173290533858125408614320781308480149086803 : Int) * 93750000000 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)))) = N3.frac (173290533858125408614320781308480149086803) (18836007551127741183400765030400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (120550448327217543573764896194560 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (3767201510225548236680153006080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (1109059418486303012915704809183 : Int) * (3767201510225548236680153006080000000000000 : Int) = (34658106827327282680787007615996848396939 : Int) * 93750000000 * 120550448327217543573764896194560 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)))) = N3.frac (34658106827327282680787007615996848396939) (3767201510225548236680153006080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-2693726986142326272080054142804399822244271 : Int) * 18836007551127741183400765030400000000000000 + (173290533858125408614320781308480149086803 : Int) * 75344030204510964733603060121600000000000000) * (75344030204510964733603060121600000000000000 : Int) = (-2000564850709824637622771017570479225897059 : Int) * 75344030204510964733603060121600000000000000 * 18836007551127741183400765030400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo))))) = N3.frac (-2000564850709824637622771017570479225897059) (75344030204510964733603060121600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (7534403020451096473360306012160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (3767201510225548236680153006080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (7534403020451096473360306012160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-269372698170609061283968174303771242400909 : Int) * 3767201510225548236680153006080000000000000 + (34658106827327282680787007615996848396939 : Int) * 7534403020451096473360306012160000000000000) * (7534403020451096473360306012160000000000000 : Int) = (-200056484515954495922394159071777545607031 : Int) * 7534403020451096473360306012160000000000000 * 3767201510225548236680153006080000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi))))) = N3.frac (-200056484515954495922394159071777545607031) (7534403020451096473360306012160000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((475067727108637443851148214936251 : Int) * 301376120818043858934412240486400 - (233098465569762781898873265781419 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (8870795969111880053401683373413 : Int) * 602752241636087717868824480972800 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))) = N3.frac (8870795969111880053401683373413) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((475067727115111148248305675589413 : Int) * 150688060409021929467206120243200 - (116549232784523920050444830227419 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (8870795977015468046526354679737 : Int) * 602752241636087717868824480972800 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))) = N3.frac (8870795977015468046526354679737) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (8870795969111880053401683373413 : Int) * (18836007551127741183400765030400000000000000 : Int) = (277212374031789319679098645401355688875529 : Int) * 93750000000 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo)))) = N3.frac (277212374031789319679098645401355688875529) (18836007551127741183400765030400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (8870795977015468046526354679737 : Int) * (18836007551127741183400765030400000000000000 : Int) = (277212374278776444461610094392939131773421 : Int) * 93750000000 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi)))) = N3.frac (277212374278776444461610094392939131773421) (18836007551127741183400765030400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-2000564850709824637622771017570479225897059 : Int) * 18836007551127741183400765030400000000000000 + (277212374031789319679098645401355688875529 : Int) * 75344030204510964733603060121600000000000000) * (75344030204510964733603060121600000000000000 : Int) = (-891715354582667358906376435965056470394943 : Int) * 75344030204510964733603060121600000000000000 * 18836007551127741183400765030400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))))) = N3.frac (-891715354582667358906376435965056470394943) (75344030204510964733603060121600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (7534403020451096473360306012160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-200056484515954495922394159071777545607031 : Int) * 18836007551127741183400765030400000000000000 + (277212374278776444461610094392939131773421 : Int) * 7534403020451096473360306012160000000000000) * (37672015102255482366801530060800000000000000 : Int) = (-445857674022219590688750606573009464488313 : Int) * 7534403020451096473360306012160000000000000 * 18836007551127741183400765030400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))))) = N3.frac (-445857674022219590688750606573009464488313) (37672015102255482366801530060800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-90291442177175174767334053241649 : Int) * 602752241636087717868824480972800 - (-351872069103788909274542331895863 : Int) * 60275224163608771786882448097280) * (602752241636087717868824480972800 : Int) = (-551042352667962838398798200520627 : Int) * 60275224163608771786882448097280 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo))) = N3.frac (-551042352667962838398798200520627) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (4709001887781935295850191257600 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (24110089665443508714752979238912 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-7054018919905682029063192279401 : Int) * 24110089665443508714752979238912 - (-14074882764289452847639425701961 : Int) * 4709001887781935295850191257600) * (602752241636087717868824480972800 : Int) = (-551042352640690978529102969214303 : Int) * 4709001887781935295850191257600 * 24110089665443508714752979238912 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi))) = N3.frac (-551042352640690978529102969214303) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-551042352667962838398798200520627 : Int) * (37672015102255482366801530060800000000000000 : Int) = (-26800705405744554754362075881653871480865319 : Int) * 187500000000 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)))) = N3.frac (-26800705405744554754362075881653871480865319) (37672015102255482366801530060800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-551042352640690978529102969214303 : Int) * (37672015102255482366801530060800000000000000 : Int) = (-26800705404418150207242147742008625025977891 : Int) * 187500000000 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)))) = N3.frac (-26800705404418150207242147742008625025977891) (37672015102255482366801530060800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 37672015102255482366801530060800000000000000 + (-26800705405744554754362075881653871480865319 : Int) * 1) * (37672015102255482366801530060800000000000000 : Int) = (-26800705405744554754362075881653871480865319 : Int) * 1 * 37672015102255482366801530060800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo))))) = N3.frac (-26800705405744554754362075881653871480865319) (37672015102255482366801530060800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 37672015102255482366801530060800000000000000 + (-26800705404418150207242147742008625025977891 : Int) * 1) * (37672015102255482366801530060800000000000000 : Int) = (-26800705404418150207242147742008625025977891 : Int) * 1 * 37672015102255482366801530060800000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi))))) = N3.frac (-26800705404418150207242147742008625025977891) (37672015102255482366801530060800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (4709001887781935295850191257600 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (30137612081804385893441224048640 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-295081944853651430656678085145447 : Int) * 4709001887781935295850191257600 - (-7054018919905682029063192279401 : Int) * 150688060409021929467206120243200) * (30137612081804385893441224048640 : Int) = (-13870667883333921145331186440923 : Int) * 150688060409021929467206120243200 * 4709001887781935295850191257600 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo))) = N3.frac (-13870667883333921145331186440923) (30137612081804385893441224048640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (60275224163608771786882448097280 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (75344030204510964733603060121600 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-590163889706587919515372564964313 : Int) * 60275224163608771786882448097280 - (-90291442177175174767334053241649 : Int) * 301376120818043858934412240486400) * (75344030204510964733603060121600 : Int) = (-34676669705178011419675574689017 : Int) * 301376120818043858934412240486400 * 60275224163608771786882448097280 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi))) = N3.frac (-34676669705178011419675574689017) (75344030204510964733603060121600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (30137612081804385893441224048640 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (3013761208180438589344122404864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-13870667883333921145331186440923 : Int) * (3013761208180438589344122404864000000000000 : Int) = (-301492224865489295616750620609776554472421 : Int) * 300000000000 * 30137612081804385893441224048640 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)))) = N3.frac (-301492224865489295616750620609776554472421) (3013761208180438589344122404864000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (75344030204510964733603060121600 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (7534403020451096473360306012160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-34676669705178011419675574689017 : Int) * (7534403020451096473360306012160000000000000 : Int) = (-753730562095107359562370230767165263685959 : Int) * 300000000000 * 75344030204510964733603060121600 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)))) = N3.frac (-753730562095107359562370230767165263685959) (7534403020451096473360306012160000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (3013761208180438589344122404864000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-26800705405744554754362075881653871480865319 : Int) * 3013761208180438589344122404864000000000000 + (-301492224865489295616750620609776554472421 : Int) * 37672015102255482366801530060800000000000000) * (75344030204510964733603060121600000000000000 : Int) = (-61138716433126341899142917278552156823541163 : Int) * 37672015102255482366801530060800000000000000 * 3013761208180438589344122404864000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo))))) = N3.frac (-61138716433126341899142917278552156823541163) (75344030204510964733603060121600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (7534403020451096473360306012160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-26800705404418150207242147742008625025977891 : Int) * 7534403020451096473360306012160000000000000 + (-753730562095107359562370230767165263685959 : Int) * 37672015102255482366801530060800000000000000) * (18836007551127741183400765030400000000000000 : Int) = (-15284679107446843502526999447922225672203843 : Int) * 37672015102255482366801530060800000000000000 * 7534403020451096473360306012160000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi))))) = N3.frac (-15284679107446843502526999447922225672203843) (18836007551127741183400765030400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-1357235799526949992654665404098653 : Int) * 301376120818043858934412240486400 - (-590163889706587919515372564964313 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (-176908020113774153623920274170027 : Int) * 602752241636087717868824480972800 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo))) = N3.frac (-176908020113774153623920274170027) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-1357235799525520109058698193445491 : Int) * 150688060409021929467206120243200 - (-295081944853651430656678085145447 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (-176908020110914386431985852863703 : Int) * 602752241636087717868824480972800 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi))) = N3.frac (-176908020110914386431985852863703) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (301376120818043858934412240486400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-176908020113774153623920274170027 : Int) * (301376120818043858934412240486400000000000000 : Int) = (-394359570660006687240039833422833933951903 : Int) * 500000000000 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)))) = N3.frac (-394359570660006687240039833422833933951903) (301376120818043858934412240486400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (301376120818043858934412240486400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-176908020110914386431985852863703 : Int) * (301376120818043858934412240486400000000000000 : Int) = (-394359570653631755446254967954671062855067 : Int) * 500000000000 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)))) = N3.frac (-394359570653631755446254967954671062855067) (301376120818043858934412240486400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (301376120818043858934412240486400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (60275224163608771786882448097280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-61138716433126341899142917278552156823541163 : Int) * 301376120818043858934412240486400000000000000 + (-394359570660006687240039833422833933951903 : Int) * 75344030204510964733603060121600000000000000) * (60275224163608771786882448097280000000000000 : Int) = (-48989845060633074856762341789526292245623311 : Int) * 75344030204510964733603060121600000000000000 * 301376120818043858934412240486400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo))))) = N3.frac (-48989845060633074856762341789526292245623311) (60275224163608771786882448097280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (301376120818043858934412240486400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (60275224163608771786882448097280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-15284679107446843502526999447922225672203843 : Int) * 301376120818043858934412240486400000000000000 + (-394359570653631755446254967954671062855067 : Int) * 18836007551127741183400765030400000000000000) * (60275224163608771786882448097280000000000000 : Int) = (-48989845057960625559175649226942056363623311 : Int) * 18836007551127741183400765030400000000000000 * 301376120818043858934412240486400000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi))))) = N3.frac (-48989845057960625559175649226942056363623311) (60275224163608771786882448097280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-1485661537642256446730705054239809 : Int) * 602752241636087717868824480972800 - (-1357235799525520109058698193445491 : Int) * 602752241636087717868824480972800) * (301376120818043858934412240486400 : Int) = (-64212869058368168836003430397159 : Int) * 602752241636087717868824480972800 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo))) = N3.frac (-64212869058368168836003430397159) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-1485661536992392960933719303586647 : Int) * 602752241636087717868824480972800 - (-1357235799526949992654665404098653 : Int) * 602752241636087717868824480972800) * (301376120818043858934412240486400 : Int) = (-64212868732721484139526949743997 : Int) * 602752241636087717868824480972800 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi))) = N3.frac (-64212868732721484139526949743997) (301376120818043858934412240486400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-64212869058368168836003430397159 : Int) * (1 : Int) = (0 : Int) * 1 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-64212868732721484139526949743997 : Int) * (1 : Int) = (0 : Int) * 1 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (60275224163608771786882448097280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (60275224163608771786882448097280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-48989845060633074856762341789526292245623311 : Int) * 1 + (0 : Int) * 60275224163608771786882448097280000000000000) * (60275224163608771786882448097280000000000000 : Int) = (-48989845060633074856762341789526292245623311 : Int) * 60275224163608771786882448097280000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo))))) = N3.frac (-48989845060633074856762341789526292245623311) (60275224163608771786882448097280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (60275224163608771786882448097280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (60275224163608771786882448097280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-48989845057960625559175649226942056363623311 : Int) * 1 + (0 : Int) * 60275224163608771786882448097280000000000000) * (60275224163608771786882448097280000000000000 : Int) = (-48989845057960625559175649226942056363623311 : Int) * 60275224163608771786882448097280000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi))))) = N3.frac (-48989845057960625559175649226942056363623311) (60275224163608771786882448097280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (301376120818043858934412240486400 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((311016603599836393623856101874317 : Int) * 301376120818043858934412240486400 - (233098465569762781898873265781419 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (-155180327539689170173890429688521 : Int) * 602752241636087717868824480972800 * 301376120818043858934412240486400 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))) = N3.frac (-155180327539689170173890429688521) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((311016603601266277219823312527479 : Int) * 150688060409021929467206120243200 - (116549232784523920050444830227419 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (-155180327536829402981956008382197 : Int) * 602752241636087717868824480972800 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))) = N3.frac (-155180327536829402981956008382197) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (75344030204510964733603060121600 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((110683770045610217456940114039693 : Int) * 602752241636087717868824480972800 - (385904751995523820985592136448181 : Int) * 602752241636087717868824480972800) * (75344030204510964733603060121600 : Int) = (-34402622743739200441081502801061 : Int) * 602752241636087717868824480972800 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.lo))) = N3.frac (-34402622743739200441081502801061) (75344030204510964733603060121600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (120550448327217543573764896194560 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((22136754009408020210581464938571 : Int) * 602752241636087717868824480972800 - (385904751994093937389624925795019 : Int) * 120550448327217543573764896194560) * (150688060409021929467206120243200 : Int) = (-68805245486763459084179400275541 : Int) * 120550448327217543573764896194560 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.hi))) = N3.frac (-68805245486763459084179400275541) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (75344030204510964733603060121600 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-155180327539689170173890429688521 : Int) * 75344030204510964733603060121600 + (-34402622743739200441081502801061 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (-430401309489602773702542452097009 : Int) * 602752241636087717868824480972800 * 75344030204510964733603060121600 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.lo)))) = N3.frac (-430401309489602773702542452097009) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-155180327536829402981956008382197 : Int) * 150688060409021929467206120243200 + (-68805245486763459084179400275541 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (-430401309483883239318673609484361 : Int) * 602752241636087717868824480972800 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.hi)))) = N3.frac (-430401309483883239318673609484361) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (1796341662514471166935040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-2017528320476100000 : Int) * (157148464642155793327314923 : Int) * (1796341662514471166935040000000000000000 : Int) = (-3170514779348863629060552599142539948403 : Int) * 2740999851248887889 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G027082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-3170514779348863629060552599142539948403) (1796341662514471166935040000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (14370733300115769335480320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-2017528320476100000 : Int) * (1257187716482548928405104471 : Int) * (14370733300115769335480320000000000000000 : Int) = (-25364118221582203206602922476147889586431 : Int) * 2740999851248887889 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G027082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-25364118221582203206602922476147889586431) (14370733300115769335480320000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (24110089665443508714752979238912 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (120550448327217543573764896194560 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (15068806040902192946720612024320 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-14074882764289452847639425701961 : Int) * 120550448327217543573764896194560 - (22136754009408020210581464938571 : Int) * 24110089665443508714752979238912) * (15068806040902192946720612024320 : Int) = (-11563895978856910556097324181047 : Int) * 24110089665443508714752979238912 * 120550448327217543573764896194560 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo))) = N3.frac (-11563895978856910556097324181047) (15068806040902192946720612024320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-351872069103788909274542331895863 : Int) * 602752241636087717868824480972800 - (110683770045610217456940114039693 : Int) * 602752241636087717868824480972800) * (150688060409021929467206120243200 : Int) = (-115638959787349781682870611483889 : Int) * 602752241636087717868824480972800 * 602752241636087717868824480972800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi))) = N3.frac (-115638959787349781682870611483889) (150688060409021929467206120243200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (1796341662514471166935040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (15068806040902192946720612024320 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (459863465603704618735370240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-3170514779348863629060552599142539948403 : Int) * 15068806040902192946720612024320 + (-11563895978856910556097324181047 : Int) * 1796341662514471166935040000000000000000) * (459863465603704618735370240000000000000000 : Int) = (-1164553882477448205131338751179043693588043 : Int) * 1796341662514471166935040000000000000000 * 15068806040902192946720612024320 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)))) = N3.frac (-1164553882477448205131338751179043693588043) (459863465603704618735370240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (14370733300115769335480320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (150688060409021929467206120243200 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (919726931207409237470740480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-25364118221582203206602922476147889586431 : Int) * 150688060409021929467206120243200 + (-115638959787349781682870611483889 : Int) * 14370733300115769335480320000000000000000) * (919726931207409237470740480000000000000000 : Int) = (-2329107764102097075064326610518685880797209 : Int) * 14370733300115769335480320000000000000000 * 150688060409021929467206120243200 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)))) = N3.frac (-2329107764102097075064326610518685880797209) (919726931207409237470740480000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (459863465603704618735370240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (459863465603704618735370240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-1164553882477448205131338751179043693588043 : Int) * 1 + (0 : Int) * 459863465603704618735370240000000000000000) * (459863465603704618735370240000000000000000 : Int) = (-1164553882477448205131338751179043693588043 : Int) * 459863465603704618735370240000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)))) + (0 : Rat)) = N3.frac (-1164553882477448205131338751179043693588043) (459863465603704618735370240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (919726931207409237470740480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (919726931207409237470740480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-2329107764102097075064326610518685880797209 : Int) * 1 + (0 : Int) * 919726931207409237470740480000000000000000) * (919726931207409237470740480000000000000000 : Int) = (-2329107764102097075064326610518685880797209 : Int) * 919726931207409237470740480000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)))) + (0 : Rat)) = N3.frac (-2329107764102097075064326610518685880797209) (919726931207409237470740480000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (919726931207409237470740480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (3678907724829636949882961920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-430401309489602773702542452097009 : Int) * 919726931207409237470740480000000000000000 - (-2329107764102097075064326610518685880797209 : Int) * 602752241636087717868824480972800) * (3678907724829636949882961920000000000000000 : Int) = (6689469938918136995920499483474835075923211 : Int) * 602752241636087717868824480972800 * 919726931207409237470740480000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.lo)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)))) + (0 : Rat))) = N3.frac (6689469938918136995920499483474835075923211) (3678907724829636949882961920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (459863465603704618735370240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (3678907724829636949882961920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-430401309483883239318673609484361 : Int) * 459863465603704618735370240000000000000000 - (-1164553882477448205131338751179043693588043 : Int) * 602752241636087717868824480972800) * (3678907724829636949882961920000000000000000 : Int) = (6689469942364243604193571279669403992063719 : Int) * 602752241636087717868824480972800 * 459863465603704618735370240000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.hi)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)))) + (0 : Rat))) = N3.frac (6689469942364243604193571279669403992063719) (3678907724829636949882961920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (75344030204510964733603060121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-891715354582667358906376435965056470394943 : Int) * (37672015102255482366801530060800000000000000 : Int) = (-891715354582667358906376435965056470394943 : Int) * 1 * 75344030204510964733603060121600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo)))))) = N3.frac (-891715354582667358906376435965056470394943) (37672015102255482366801530060800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-445857674022219590688750606573009464488313 : Int) * (18836007551127741183400765030400000000000000 : Int) = (-445857674022219590688750606573009464488313 : Int) * 1 * 37672015102255482366801530060800000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi)))))) = N3.frac (-445857674022219590688750606573009464488313) (18836007551127741183400765030400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (3678907724829636949882961920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (18836007551127741183400765030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (470900188778193529585019125760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((6689469938918136995920499483474835075923211 : Int) * 18836007551127741183400765030400000000000000 - (-445857674022219590688750606573009464488313 : Int) * 3678907724829636949882961920000000000000000) * (470900188778193529585019125760000000000000000 : Int) = (867398594032077025245042699049104126330378833 : Int) * 3678907724829636949882961920000000000000000 * 18836007551127741183400765030400000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.lo)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))))))) = N3.frac (867398594032077025245042699049104126330378833) (470900188778193529585019125760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (3678907724829636949882961920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (37672015102255482366801530060800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (941800377556387059170038251520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((6689469942364243604193571279669403992063719 : Int) * 37672015102255482366801530060800000000000000 - (-891715354582667358906376435965056470394943 : Int) * 3678907724829636949882961920000000000000000) * (941800377556387059170038251520000000000000000 : Int) = (1734797189109813046646213658494493833728185639 : Int) * 3678907724829636949882961920000000000000000 * 37672015102255482366801530060800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.hi)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))))))) = N3.frac (1734797189109813046646213658494493833728185639) (941800377556387059170038251520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (470900188778193529585019125760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (60275224163608771786882448097280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((867398594032077025245042699049104126330378833 : Int) * 60275224163608771786882448097280000000000000 - (-48989845057960625559175649226942056363623311 : Int) * 470900188778193529585019125760000000000000000) * (7534403020451096473360306012160000000000000000 : Int) = (20002108136758310598817639338153423066738975203 : Int) * 470900188778193529585019125760000000000000000 * 60275224163608771786882448097280000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.lo)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)))))) = N3.frac (20002108136758310598817639338153423066738975203) (7534403020451096473360306012160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (941800377556387059170038251520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (60275224163608771786882448097280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((1734797189109813046646213658494493833728185639 : Int) * 60275224163608771786882448097280000000000000 - (-48989845060633074856762341789526292245623311 : Int) * 941800377556387059170038251520000000000000000) * (7534403020451096473360306012160000000000000000 : Int) = (20002108145457638730265001991646737200528398987 : Int) * 941800377556387059170038251520000000000000000 * 60275224163608771786882448097280000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.hi)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)))))) = N3.frac (20002108145457638730265001991646737200528398987) (7534403020451096473360306012160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (47868405853 : Int) * (274877906944 : Int) = (47868405853 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G027082FS48.d.lo) = N3.frac (47868405853) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (2991775393 : Int) * (17179869184 : Int) = (2991775393 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G027082FS48.d.hi) = N3.frac (2991775393) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((20002108136758310598817639338153423066738975203 : Int) * 17179869184 - (2991775393 : Int) * 7534403020451096473360306012160000000000000000) * (7534403020451096473360306012160000000000000000 : Int) = (18690035191609017302029492877833423066738975203 : Int) * 7534403020451096473360306012160000000000000000 * 17179869184 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.lo)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G027082FS48.d.hi)) = N3.frac (18690035191609017302029492877833423066738975203) (7534403020451096473360306012160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((20002108145457638730265001991646737200528398987 : Int) * 274877906944 - (47868405853 : Int) * 7534403020451096473360306012160000000000000000) * (7534403020451096473360306012160000000000000000 : Int) = (18690035212231694786409517848476737200528398987 : Int) * 7534403020451096473360306012160000000000000000 * 274877906944 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.hi)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G027082FS48.d.lo)) = N3.frac (18690035212231694786409517848476737200528398987) (7534403020451096473360306012160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G027082D.lo = N3.frac (18690035191609017302029492877833423066738975203) (7534403020451096473360306012160000000000000000) := by simp only [q11EdgeS005G027082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G027082D.hi = N3.frac (18690035212231694786409517848476737200528398987) (7534403020451096473360306012160000000000000000) := by simp only [q11EdgeS005G027082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (18690035191609017302029492877833423066738975203 : Int) * 7534403020451096473360306012160000000000000000 = (18690035191609017302029492877833423066738975203 : Int) * 7534403020451096473360306012160000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.lo)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G027082FS48.d.hi)) = q11EdgeS005G027082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (7534403020451096473360306012160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (18690035212231694786409517848476737200528398987 : Int) * 7534403020451096473360306012160000000000000000 = (18690035212231694786409517848476737200528398987 : Int) * 7534403020451096473360306012160000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E2.l.hi) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E2.a.hi)))) - (((q11EdgeS005G027082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * q11EdgeS005G027082E0.l.lo) + (q11EdgeS005G027082Yp * q11EdgeS005G027082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 0 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 5 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 6 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 7 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082PE.getD 8 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 0 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 1 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 2 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 4 dflt).l.hi) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G027082Xp * (q11EdgeS005G027082FE.getD 3 dflt).l.lo) + (q11EdgeS005G027082Yp * (q11EdgeS005G027082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G027082FS48.d.lo)) = q11EdgeS005G027082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G027082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S = q11EdgeS005G027082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S q11EdgeS005G027082X q11EdgeS005G027082Y q11EdgeS005G027082PE q11EdgeS005G027082FE q11EdgeS005G027082E0 q11EdgeS005G027082E2 q11LiteralS005G027082FS48 q11EdgeS005G027082W
    q11EdgeS005G027082X_exact q11EdgeS005G027082Y_exact q11EdgeS005G027082PE_exact q11EdgeS005G027082FE_exact q11EdgeS005G027082E0_exact q11EdgeS005G027082E2_exact q11LiteralS005G027082FS48_exact q11EdgeS005G027082WCore_exact
theorem q11EdgeS005G027082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S = (q11EdgeS005G027082W, q11EdgeS005G027082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G027082C q11LiteralS005G027082S q11EdgeS005G027082X q11EdgeS005G027082Y q11EdgeS005G027082Xp q11EdgeS005G027082Yp q11EdgeS005G027082PE q11EdgeS005G027082FE q11EdgeS005G027082E0 q11EdgeS005G027082E2 q11LiteralS005G027082FS48 q11EdgeS005G027082W q11EdgeS005G027082D
    q11EdgeS005G027082X_exact q11EdgeS005G027082Y_exact q11EdgeS005G027082Xp_exact q11EdgeS005G027082Yp_exact q11EdgeS005G027082PE_exact q11EdgeS005G027082FE_exact q11EdgeS005G027082E0_exact q11EdgeS005G027082E2_exact q11LiteralS005G027082FS48_exact q11EdgeS005G027082WCore_exact q11EdgeS005G027082DCore_exact
def q11EdgeS005G027082TAtanMagnitude : Rat := ((1578290167 : Rat) / 500000000)
def q11EdgeS005G027082TAtanReduced : Rat := ((500000000 : Rat) / 1578290167)
def q11EdgeS005G027082TAtanRatio : Rat := ((421709833 : Rat) / 6813160668)
def q11EdgeS005G027082TAtanDown : Rat := ((8506970691 : Rat) / 137438953472)
def q11EdgeS005G027082TAtanUp : Rat := ((68055765529 : Rat) / 1099511627776)
def q11EdgeS005G027082TAtanIndex : Nat := 1
theorem q11EdgeS005G027082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G027082T = q11EdgeS005G027082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G027082T = N3.frac (1578290167) (500000000) := by simp only [q11LiteralS005G027082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 500000000 ≤ (1578290167 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G027082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082TAtanMagnitude = N3.frac (1578290167) (500000000) := by simp only [q11EdgeS005G027082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1578290167 : Int) * 500000000 = (1578290167 : Int) * 500000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G027082T = q11EdgeS005G027082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G027082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082TAtanMagnitude = q11EdgeS005G027082TAtanReduced := by
  have hBridge1 : q11EdgeS005G027082TAtanMagnitude = N3.frac (1578290167) (500000000) := by simp only [q11EdgeS005G027082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G027082TAtanReduced = N3.frac (500000000) (1578290167) := by simp only [q11EdgeS005G027082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (500000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 500000000 < (1578290167 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G027082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 500000000 * (1578290167 : Int) = (500000000 : Int) * 1 * (1578290167 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G027082TAtanMagnitude) = N3.frac (500000000) (1578290167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G027082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G027082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G027082TAtanMagnitude) = N3.frac (500000000) (1578290167) := hBridge14.trans hBridge13
  have hInt16 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500000000 : Int) * 1578290167 = (500000000 : Int) * 1578290167 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G027082TAtanMagnitude) = q11EdgeS005G027082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G027082TAtanIndex_exact : atIdx q11EdgeS005G027082TAtanReduced = q11EdgeS005G027082TAtanIndex := by
  have hBridge1 : q11EdgeS005G027082TAtanReduced = N3.frac (500000000) (1578290167) := by simp only [q11EdgeS005G027082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (1578290167 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 1578290167 ≤ (500000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (1578290167 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (500000000 : Int) * 8 < (3 : Int) * 1578290167 := by decide +kernel
  have hBridge33 : q11EdgeS005G027082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G027082TAtanIndex]
theorem q11EdgeS005G027082TAtanRatio_exact : (q11EdgeS005G027082TAtanReduced - (q11EdgeS005G027082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082TAtanReduced * ((q11EdgeS005G027082TAtanIndex : Rat) / 4)) = q11EdgeS005G027082TAtanRatio := by
  have hBridge1 : q11EdgeS005G027082TAtanReduced = N3.frac (500000000) (1578290167) := by simp only [q11EdgeS005G027082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G027082TAtanRatio = N3.frac (421709833) (6813160668) := by simp only [q11EdgeS005G027082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G027082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G027082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G027082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G027082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (6313160668 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((500000000 : Int) * 4 - (1 : Int) * 1578290167) * (6313160668 : Int) = (421709833 : Int) * 1578290167 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G027082TAtanReduced - ((q11EdgeS005G027082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (421709833) (6313160668) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (500000000 : Int) * (1 : Int) * (1578290167 : Int) = (125000000 : Int) * 1578290167 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082TAtanReduced * ((q11EdgeS005G027082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (125000000) (1578290167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1578290167 + (125000000 : Int) * 1) * (1578290167 : Int) = (1703290167 : Int) * 1 * 1578290167 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G027082TAtanReduced * ((q11EdgeS005G027082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1703290167) (1578290167) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6313160668 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1578290167 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6813160668 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1703290167 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (421709833 : Int) * 1578290167 * (6813160668 : Int) = (421709833 : Int) * 6313160668 * (1703290167 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G027082TAtanReduced - ((q11EdgeS005G027082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082TAtanReduced * ((q11EdgeS005G027082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (421709833) (6813160668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (6813160668 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6813160668 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (421709833 : Int) * 6813160668 = (421709833 : Int) * 6813160668 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082TAtanReduced - ((q11EdgeS005G027082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082TAtanReduced * ((q11EdgeS005G027082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082TAtanDown_exact : rdn q11EdgeS005G027082TAtanRatio = q11EdgeS005G027082TAtanDown := by
  have hBridge1 : q11EdgeS005G027082TAtanRatio = N3.frac (421709833) (6813160668) := by simp only [q11EdgeS005G027082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (6813160668 : Nat) := by decide +kernel
  have hInt3 : (68055765528 : Int) * 6813160668 ≤ (421709833 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (421709833 : Int) * 1099511627776 < ((68055765528 : Int)+1) * 6813160668 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G027082TAtanRatio * (1099511627776 : Rat)⌋ = (68055765528 : Int) := N3.floor_mul (68055765528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G027082TAtanRatio) = N3.frac (68055765528) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (68055765528 : Int) * 137438953472 = (8506970691 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G027082TAtanRatio) = q11EdgeS005G027082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G027082TAtanUp_exact : rup q11EdgeS005G027082TAtanRatio = q11EdgeS005G027082TAtanUp := by
  have hBridge1 : q11EdgeS005G027082TAtanRatio = N3.frac (421709833) (6813160668) := by simp only [q11EdgeS005G027082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G027082TAtanRatio) = N3.frac (-421709833) (6813160668) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (421709833) (6813160668))
  have hInt3 : 0 < (6813160668 : Nat) := by decide +kernel
  have hInt4 : (-68055765529 : Int) * 6813160668 ≤ (-421709833 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-421709833 : Int) * 1099511627776 < ((-68055765529 : Int)+1) * 6813160668 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G027082TAtanRatio) * (1099511627776 : Rat)⌋ = (-68055765529 : Int) := N3.floor_mul (-68055765529 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G027082TAtanRatio) = N3.frac (68055765529) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082TAtanUp = N3.frac (68055765529) (1099511627776) := by simp only [q11EdgeS005G027082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68055765529 : Int) * 1099511627776 = (68055765529 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G027082TAtanRatio) = q11EdgeS005G027082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G027082TAtanH0 : Rat := ((924709728497942174855057341998839975671915138267394426799669932223726898573706274334754111805587532920773313764453 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G027082TAtanH1 : Rat := ((48903812331943356355061489595549168686362408375679994850632279660337359639447584559656073481 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G027082TAtanH2 : Rat := ((517562984109954340127369100088017199270981676552929065807077888944853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G027082TAtanH3 : Rat := ((3913272343003094048939917903069964234616440631 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G027082TAtanH4 : Rat := ((207132808293226592245295 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G027082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082TAtanP1 : Rat := ((72368550337533017481 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G027082TAtanP2 : Rat := ((5237207077956050218377782989829051585361 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G027082TAtanP3 : Rat := ((379009084049146626226539935298015304475770510513305176695641 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G027082TAtanP4 : Rat := ((27428337977392949869225073087866062509809630688833436610989060979247587469500321 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G027082TAtanP5 : Rat := ((1984949057591830244256658894028192796534482075096589808330362840044004112374058374874478402428111401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G027082TAtanP6 : Rat := ((143647885791773091578037945602891318134317618475242928846504682246525313718193309076211367847460671116363228359548400881 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G027082TAtanH6_exact : hsum (-q11EdgeS005G027082TAtanDown ^ 2) 6 0 = q11EdgeS005G027082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G027082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G027082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G027082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G027082TAtanH5_exact : hsum (-q11EdgeS005G027082TAtanDown ^ 2) 5 1 = q11EdgeS005G027082TAtanH5 := by
  have hBridge1 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (-72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-72368550337533017481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH6)) = q11EdgeS005G027082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G027082TAtanDown ^ 2) 5 0 q11EdgeS005G027082TAtanH6 q11EdgeS005G027082TAtanH5
    q11EdgeS005G027082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_363aaca64a3fe810 : q11EdgeS005G027082TAtanH4 = N3.frac (207132808293226592245295) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanH4_exact : hsum (-q11EdgeS005G027082TAtanDown ^ 2) 4 2 = q11EdgeS005G027082TAtanH4 := by
  have hBridge1 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (-72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-72368550337533017481 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-72368550337533017481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH5) = N3.frac (-72368550337533017481) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-72368550337533017481 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207132808293226592245295 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH5)) = N3.frac (207132808293226592245295) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082TAtanH4 = N3.frac (207132808293226592245295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_363aaca64a3fe810
  have hInt23 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (207132808293226592245295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207132808293226592245295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH5)) = q11EdgeS005G027082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G027082TAtanDown ^ 2) 4 1 q11EdgeS005G027082TAtanH5 q11EdgeS005G027082TAtanH4
    q11EdgeS005G027082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_4e265b5e81756857 : q11EdgeS005G027082TAtanH3 = N3.frac (3913272343003094048939917903069964234616440631) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanH3_exact : hsum (-q11EdgeS005G027082TAtanDown ^ 2) 3 3 = q11EdgeS005G027082TAtanH3 := by
  have hBridge1 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (-72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082TAtanH4 = N3.frac (207132808293226592245295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_363aaca64a3fe810
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-72368550337533017481 : Int) * (207132808293226592245295 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1665544562613660567195501845163912919444655 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH4) = N3.frac (-1665544562613660567195501845163912919444655) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1665544562613660567195501845163912919444655 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3913272343003094048939917903069964234616440631 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH4)) = N3.frac (3913272343003094048939917903069964234616440631) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082TAtanH3 = N3.frac (3913272343003094048939917903069964234616440631) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4e265b5e81756857
  have hInt23 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (3913272343003094048939917903069964234616440631 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3913272343003094048939917903069964234616440631 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH4)) = q11EdgeS005G027082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G027082TAtanDown ^ 2) 3 2 q11EdgeS005G027082TAtanH4 q11EdgeS005G027082TAtanH3
    q11EdgeS005G027082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_dbc390b455345aa1 : q11EdgeS005G027082TAtanH2 = N3.frac (517562984109954340127369100088017199270981676552929065807077888944853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanH2_exact : hsum (-q11EdgeS005G027082TAtanDown ^ 2) 2 4 = q11EdgeS005G027082TAtanH2 := by
  have hBridge1 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (-72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082TAtanH3 = N3.frac (3913272343003094048939917903069964234616440631) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4e265b5e81756857
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-72368550337533017481 : Int) * (3913272343003094048939917903069964234616440631 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-283197846539095183994188067422138239306670716195390890833321670511 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH3) = N3.frac (-283197846539095183994188067422138239306670716195390890833321670511) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-283197846539095183994188067422138239306670716195390890833321670511 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517562984109954340127369100088017199270981676552929065807077888944853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH3)) = N3.frac (517562984109954340127369100088017199270981676552929065807077888944853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082TAtanH2 = N3.frac (517562984109954340127369100088017199270981676552929065807077888944853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dbc390b455345aa1
  have hInt23 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (517562984109954340127369100088017199270981676552929065807077888944853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517562984109954340127369100088017199270981676552929065807077888944853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH3)) = q11EdgeS005G027082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G027082TAtanDown ^ 2) 2 3 q11EdgeS005G027082TAtanH3 q11EdgeS005G027082TAtanH2
    q11EdgeS005G027082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_ffa5685ed1a029ee : q11EdgeS005G027082TAtanH1 = N3.frac (48903812331943356355061489595549168686362408375679994850632279660337359639447584559656073481) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanH1_exact : hsum (-q11EdgeS005G027082TAtanDown ^ 2) 1 5 = q11EdgeS005G027082TAtanH1 := by
  have hBridge1 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (-72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082TAtanH2 = N3.frac (517562984109954340127369100088017199270981676552929065807077888944853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dbc390b455345aa1
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-72368550337533017481 : Int) * (517562984109954340127369100088017199270981676552929065807077888944853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-37455282868405031924328260600497771312849948968865393433283300750813462035901644293975293 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH2) = N3.frac (-37455282868405031924328260600497771312849948968865393433283300750813462035901644293975293) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-37455282868405031924328260600497771312849948968865393433283300750813462035901644293975293 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48903812331943356355061489595549168686362408375679994850632279660337359639447584559656073481 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH2)) = N3.frac (48903812331943356355061489595549168686362408375679994850632279660337359639447584559656073481) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082TAtanH1 = N3.frac (48903812331943356355061489595549168686362408375679994850632279660337359639447584559656073481) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ffa5685ed1a029ee
  have hInt23 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (48903812331943356355061489595549168686362408375679994850632279660337359639447584559656073481 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48903812331943356355061489595549168686362408375679994850632279660337359639447584559656073481 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH2)) = q11EdgeS005G027082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G027082TAtanDown ^ 2) 1 4 q11EdgeS005G027082TAtanH2 q11EdgeS005G027082TAtanH1
    q11EdgeS005G027082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_8b38df6a251f219f : q11EdgeS005G027082TAtanH0 = N3.frac (924709728497942174855057341998839975671915138267394426799669932223726898573706274334754111805587532920773313764453) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanH0_exact : hsum (-q11EdgeS005G027082TAtanDown ^ 2) 0 6 = q11EdgeS005G027082TAtanH0 := by
  have hBridge1 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (-72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082TAtanH1 = N3.frac (48903812331943356355061489595549168686362408375679994850632279660337359639447584559656073481) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ffa5685ed1a029ee
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-72368550337533017481 : Int) * (48903812331943356355061489595549168686362408375679994850632279660337359639447584559656073481 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-1179699334813836908091488479388254000673949814221599027972460393131187487476958416374581317623680562536731173787 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH1) = N3.frac (-1179699334813836908091488479388254000673949814221599027972460393131187487476958416374581317623680562536731173787) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-1179699334813836908091488479388254000673949814221599027972460393131187487476958416374581317623680562536731173787 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924709728497942174855057341998839975671915138267394426799669932223726898573706274334754111805587532920773313764453 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH1)) = N3.frac (924709728497942174855057341998839975671915138267394426799669932223726898573706274334754111805587532920773313764453) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082TAtanH0 = N3.frac (924709728497942174855057341998839975671915138267394426799669932223726898573706274334754111805587532920773313764453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8b38df6a251f219f
  have hInt23 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (924709728497942174855057341998839975671915138267394426799669932223726898573706274334754111805587532920773313764453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924709728497942174855057341998839975671915138267394426799669932223726898573706274334754111805587532920773313764453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G027082TAtanDown ^ 2)) * q11EdgeS005G027082TAtanH1)) = q11EdgeS005G027082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G027082TAtanDown ^ 2) 0 5 q11EdgeS005G027082TAtanH1 q11EdgeS005G027082TAtanH0
    q11EdgeS005G027082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G027082TAtanP0_exact : (q11EdgeS005G027082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G027082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_6633f84f73e679a9 : q11EdgeS005G027082TAtanP1 = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanP1_exact : (q11EdgeS005G027082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082TAtanP1 := by
  have hBridge1 : q11EdgeS005G027082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge9 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (72368550337533017481 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G027082TAtanP0 * (q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G027082TAtanP1 = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6633f84f73e679a9
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72368550337533017481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (72368550337533017481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082TAtanP0 * (q11EdgeS005G027082TAtanDown ^ 2)) = q11EdgeS005G027082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082TAtanDown ^ 2) 0 q11EdgeS005G027082TAtanP0 q11EdgeS005G027082TAtanP1 q11EdgeS005G027082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_95626f5053631373 : q11EdgeS005G027082TAtanP2 = N3.frac (5237207077956050218377782989829051585361) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanP2_exact : (q11EdgeS005G027082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082TAtanP2 := by
  have hBridge1 : q11EdgeS005G027082TAtanP1 = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6633f84f73e679a9
  have hBridge2 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge9 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (72368550337533017481 : Int) * (72368550337533017481 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5237207077956050218377782989829051585361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G027082TAtanP1 * (q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (5237207077956050218377782989829051585361) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G027082TAtanP2 = N3.frac (5237207077956050218377782989829051585361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_95626f5053631373
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5237207077956050218377782989829051585361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5237207077956050218377782989829051585361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082TAtanP1 * (q11EdgeS005G027082TAtanDown ^ 2)) = q11EdgeS005G027082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082TAtanDown ^ 2) 1 q11EdgeS005G027082TAtanP1 q11EdgeS005G027082TAtanP2 q11EdgeS005G027082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_6b30ea729896e120 : q11EdgeS005G027082TAtanP3 = N3.frac (379009084049146626226539935298015304475770510513305176695641) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanP3_exact : (q11EdgeS005G027082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082TAtanP3 := by
  have hBridge1 : q11EdgeS005G027082TAtanP2 = N3.frac (5237207077956050218377782989829051585361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_95626f5053631373
  have hBridge2 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge9 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (5237207077956050218377782989829051585361 : Int) * (72368550337533017481 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (379009084049146626226539935298015304475770510513305176695641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G027082TAtanP2 * (q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (379009084049146626226539935298015304475770510513305176695641) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G027082TAtanP3 = N3.frac (379009084049146626226539935298015304475770510513305176695641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6b30ea729896e120
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379009084049146626226539935298015304475770510513305176695641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (379009084049146626226539935298015304475770510513305176695641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082TAtanP2 * (q11EdgeS005G027082TAtanDown ^ 2)) = q11EdgeS005G027082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082TAtanDown ^ 2) 2 q11EdgeS005G027082TAtanP2 q11EdgeS005G027082TAtanP3 q11EdgeS005G027082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_7aae34ebfe523675 : q11EdgeS005G027082TAtanP4 = N3.frac (27428337977392949869225073087866062509809630688833436610989060979247587469500321) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanP4_exact : (q11EdgeS005G027082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082TAtanP4 := by
  have hBridge1 : q11EdgeS005G027082TAtanP3 = N3.frac (379009084049146626226539935298015304475770510513305176695641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6b30ea729896e120
  have hBridge2 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge9 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (379009084049146626226539935298015304475770510513305176695641 : Int) * (72368550337533017481 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (27428337977392949869225073087866062509809630688833436610989060979247587469500321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G027082TAtanP3 * (q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (27428337977392949869225073087866062509809630688833436610989060979247587469500321) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G027082TAtanP4 = N3.frac (27428337977392949869225073087866062509809630688833436610989060979247587469500321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7aae34ebfe523675
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27428337977392949869225073087866062509809630688833436610989060979247587469500321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (27428337977392949869225073087866062509809630688833436610989060979247587469500321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082TAtanP3 * (q11EdgeS005G027082TAtanDown ^ 2)) = q11EdgeS005G027082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082TAtanDown ^ 2) 3 q11EdgeS005G027082TAtanP3 q11EdgeS005G027082TAtanP4 q11EdgeS005G027082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_ccc122dfab93eea0 : q11EdgeS005G027082TAtanP5 = N3.frac (1984949057591830244256658894028192796534482075096589808330362840044004112374058374874478402428111401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanP5_exact : (q11EdgeS005G027082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082TAtanP5 := by
  have hBridge1 : q11EdgeS005G027082TAtanP4 = N3.frac (27428337977392949869225073087866062509809630688833436610989060979247587469500321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7aae34ebfe523675
  have hBridge2 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge9 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (27428337977392949869225073087866062509809630688833436610989060979247587469500321 : Int) * (72368550337533017481 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1984949057591830244256658894028192796534482075096589808330362840044004112374058374874478402428111401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G027082TAtanP4 * (q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (1984949057591830244256658894028192796534482075096589808330362840044004112374058374874478402428111401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G027082TAtanP5 = N3.frac (1984949057591830244256658894028192796534482075096589808330362840044004112374058374874478402428111401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ccc122dfab93eea0
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1984949057591830244256658894028192796534482075096589808330362840044004112374058374874478402428111401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1984949057591830244256658894028192796534482075096589808330362840044004112374058374874478402428111401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082TAtanP4 * (q11EdgeS005G027082TAtanDown ^ 2)) = q11EdgeS005G027082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082TAtanDown ^ 2) 4 q11EdgeS005G027082TAtanP4 q11EdgeS005G027082TAtanP5 q11EdgeS005G027082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_94c300b2e55fbdd7 : q11EdgeS005G027082TAtanP6 = N3.frac (143647885791773091578037945602891318134317618475242928846504682246525313718193309076211367847460671116363228359548400881) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanP6_exact : (q11EdgeS005G027082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082TAtanP6 := by
  have hBridge1 : q11EdgeS005G027082TAtanP5 = N3.frac (1984949057591830244256658894028192796534482075096589808330362840044004112374058374874478402428111401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ccc122dfab93eea0
  have hBridge2 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (8506970691 : Int) * (8506970691 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (72368550337533017481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G027082TAtanDown ^ 2) = (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanDown) := pow_two q11EdgeS005G027082TAtanDown
  have hBridge9 : (q11EdgeS005G027082TAtanDown ^ 2) = N3.frac (72368550337533017481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1984949057591830244256658894028192796534482075096589808330362840044004112374058374874478402428111401 : Int) * (72368550337533017481 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (143647885791773091578037945602891318134317618475242928846504682246525313718193309076211367847460671116363228359548400881 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G027082TAtanP5 * (q11EdgeS005G027082TAtanDown ^ 2)) = N3.frac (143647885791773091578037945602891318134317618475242928846504682246525313718193309076211367847460671116363228359548400881) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G027082TAtanP6 = N3.frac (143647885791773091578037945602891318134317618475242928846504682246525313718193309076211367847460671116363228359548400881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_94c300b2e55fbdd7
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143647885791773091578037945602891318134317618475242928846504682246525313718193309076211367847460671116363228359548400881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (143647885791773091578037945602891318134317618475242928846504682246525313718193309076211367847460671116363228359548400881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082TAtanP5 * (q11EdgeS005G027082TAtanDown ^ 2)) = q11EdgeS005G027082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082TAtanDown ^ 2) 5 q11EdgeS005G027082TAtanP5 q11EdgeS005G027082TAtanP6 q11EdgeS005G027082TAtanP5_exact hBridge19
def q11EdgeS005G027082TAtanSeries : QI := ⟨((1931716523390196100547986209122085127569230380659128898122814652899087240710861438608901395366725612874892733406790524136775856386221605687031977581 : Rat) / (5005 * 2 ^ 481)), ((1931716523418617571299883926569674783933462930788992737677836736425575395031863296926360831846084493529799160588907258234041180644383173509421509011 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS005G027082TAtanShifted : QI := ⟨((914285851097233049186983343792447844787211624349389550839772948185833291260943769843099567145334061914625596523218363532230634643197228485233999316412212883531997 : Rat) / (477313995361328125 * 2 ^ 481)), ((914285851099943531862001189272881863955730847245042610703446064711735169309001533958352956378973835127984948193049433798943305867716207406433454568401515659089699 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G027082TAtanPositive : QI := ⟨((3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781 : Rat) / (477313995361328125 * 2 ^ 481)), ((3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G027082TAtanValue : QI := ⟨((1389782883571 : Rat) / 1099511627776), ((1389782883573 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_be7b35c603270e04 : q11EdgeS005G027082TAtanSeries.lo = N3.frac (1931716523390196100547986209122085127569230380659128898122814652899087240710861438608901395366725612874892733406790524136775856386221605687031977581) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_a2fc1a27b00b2a7c : q11EdgeS005G027082TAtanSeries.hi = N3.frac (1931716523418617571299883926569674783933462930788992737677836736425575395031863296926360831846084493529799160588907258234041180644383173509421509011) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G027082TAtanSeries_exact : atser q11EdgeS005G027082TAtanRatio = q11EdgeS005G027082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G027082TAtanRatio q11EdgeS005G027082TAtanDown q11EdgeS005G027082TAtanUp q11EdgeS005G027082TAtanH0 q11EdgeS005G027082TAtanP6 q11EdgeS005G027082TAtanSeries
    q11EdgeS005G027082TAtanDown_exact q11EdgeS005G027082TAtanUp_exact q11EdgeS005G027082TAtanH0_exact q11EdgeS005G027082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G027082TAtanSeries.lo = N3.frac (1931716523390196100547986209122085127569230380659128898122814652899087240710861438608901395366725612874892733406790524136775856386221605687031977581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_be7b35c603270e04
      have hBridge3 : q11EdgeS005G027082TAtanSeries.hi = N3.frac (1931716523418617571299883926569674783933462930788992737677836736425575395031863296926360831846084493529799160588907258234041180644383173509421509011) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2fc1a27b00b2a7c
      have hBridge4 : q11EdgeS005G027082TAtanDown = N3.frac (8506970691) (137438953472) := by simp only [q11EdgeS005G027082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G027082TAtanUp = N3.frac (68055765529) (1099511627776) := by simp only [q11EdgeS005G027082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G027082TAtanH0 = N3.frac (924709728497942174855057341998839975671915138267394426799669932223726898573706274334754111805587532920773313764453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8b38df6a251f219f
      have hBridge7 : q11EdgeS005G027082TAtanP6 = N3.frac (143647885791773091578037945602891318134317618475242928846504682246525313718193309076211367847460671116363228359548400881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_94c300b2e55fbdd7
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 137438953472 ≤ (8506970691 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G027082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (8506970691 : Int) * (924709728497942174855057341998839975671915138267394426799669932223726898573706274334754111805587532920773313764453 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (7866478558014561535304769981508495029040135113079936909721537041901201180954848979008558751821870232592016205249148548647023 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanH0) = N3.frac (7866478558014561535304769981508495029040135113079936909721537041901201180954848979008558751821870232592016205249148548647023) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (8506970691 : Int) * (143647885791773091578037945602891318134317618475242928846504682246525313718193309076211367847460671116363228359548400881 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1222008354254729018976827742529648768226996781653811704802213769665458880390250713783634391599367687962092234164818256290585578771 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanP6) = N3.frac (1222008354254729018976827742529648768226996781653811704802213769665458880390250713783634391599367687962092234164818256290585578771) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (1222008354254729018976827742529648768226996781653811704802213769665458880390250713783634391599367687962092234164818256290585578771 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1222008354254729018976827742529648768226996781653811704802213769665458880390250713783634391599367687962092234164818256290585578771 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (1222008354254729018976827742529648768226996781653811704802213769665458880390250713783634391599367687962092234164818256290585578771) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt33 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt35 : ((7866478558014561535304769981508495029040135113079936909721537041901201180954848979008558751821870232592016205249148548647023 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1222008354254729018976827742529648768226996781653811704802213769665458880390250713783634391599367687962092234164818256290585578771 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1931716523390196100547986209122085127569230380659128898122814652899087240710861438608901395366725612874892733406790524136775856386221605687031977581 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanH0) - ((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1931716523390196100547986209122085127569230380659128898122814652899087240710861438608901395366725612874892733406790524136775856386221605687031977581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt38 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt40 : ((7866478558014561535304769981508495029040135113079936909721537041901201180954848979008558751821870232592016205249148548647023 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1222008354254729018976827742529648768226996781653811704802213769665458880390250713783634391599367687962092234164818256290585578771 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1931716523390197041494418985263429739726592128488680432910336526334099938415464081012239295859775226273374264919910254947796163296278949437927631251 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanH0) + ((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1931716523390197041494418985263429739726592128488680432910336526334099938415464081012239295859775226273374264919910254947796163296278949437927631251) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((68055765529 : Int) * 137438953472 - (8506970691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
      have hBridge46 : (q11EdgeS005G027082TAtanUp - q11EdgeS005G027082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt50 : ((1931716523390197041494418985263429739726592128488680432910336526334099938415464081012239295859775226273374264919910254947796163296278949437927631251 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1931716523418617571299883926569674783933462930788992737677836736425575395031863296926360831846084493529799160588907258234041180644383173509421509011 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanH0) + ((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G027082TAtanUp - q11EdgeS005G027082TAtanDown)) = N3.frac (1931716523418617571299883926569674783933462930788992737677836736425575395031863296926360831846084493529799160588907258234041180644383173509421509011) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (1931716523390196100547986209122085127569230380659128898122814652899087240710861438608901395366725612874892733406790524136775856386221605687031977581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1931716523390196100547986209122085127569230380659128898122814652899087240710861438608901395366725612874892733406790524136775856386221605687031977581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanH0) - ((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G027082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (1931716523418617571299883926569674783933462930788992737677836736425575395031863296926360831846084493529799160588907258234041180644383173509421509011 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1931716523418617571299883926569674783933462930788992737677836736425575395031863296926360831846084493529799160588907258234041180644383173509421509011 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanH0) + ((q11EdgeS005G027082TAtanDown * q11EdgeS005G027082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G027082TAtanUp - q11EdgeS005G027082TAtanDown)) = q11EdgeS005G027082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_84827a52983b481d : q11EdgeS005G027082TAtanShifted.lo = N3.frac (914285851097233049186983343792447844787211624349389550839772948185833291260943769843099567145334061914625596523218363532230634643197228485233999316412212883531997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_2013b65f6abe92c5 : q11EdgeS005G027082TAtanShifted.hi = N3.frac (914285851099943531862001189272881863955730847245042610703446064711735169309001533958352956378973835127984948193049433798943305867716207406433454568401515659089699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G027082TAtanShifted_exact : atanS q11EdgeS005G027082TAtanReduced = q11EdgeS005G027082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G027082TAtanReduced q11EdgeS005G027082TAtanRatio q11EdgeS005G027082TAtanIndex q11EdgeS005G027082TAtanSeries q11EdgeS005G027082TAtanShifted
    q11EdgeS005G027082TAtanIndex_exact q11EdgeS005G027082TAtanRatio_exact q11EdgeS005G027082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G027082TAtanShifted.lo = N3.frac (914285851097233049186983343792447844787211624349389550839772948185833291260943769843099567145334061914625596523218363532230634643197228485233999316412212883531997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_84827a52983b481d
      have hBridge3 : q11EdgeS005G027082TAtanShifted.hi = N3.frac (914285851099943531862001189272881863955730847245042610703446064711735169309001533958352956378973835127984948193049433798943305867716207406433454568401515659089699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2013b65f6abe92c5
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
      have hBridge22 : q11EdgeS005G027082TAtanSeries.lo = N3.frac (1931716523390196100547986209122085127569230380659128898122814652899087240710861438608901395366725612874892733406790524136775856386221605687031977581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_be7b35c603270e04
      have hBridge23 : q11EdgeS005G027082TAtanSeries.hi = N3.frac (1931716523418617571299883926569674783933462930788992737677836736425575395031863296926360831846084493529799160588907258234041180644383173509421509011) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2fc1a27b00b2a7c
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((61244665781716038543 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1931716523390196100547986209122085127569230380659128898122814652899087240710861438608901395366725612874892733406790524136775856386221605687031977581 : Int) * 250000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (914285851097233049186983343792447844787211624349389550839772948185833291260943769843099567145334061914625596523218363532230634643197228485233999316412212883531997 : Int) * 250000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G027082TAtanSeries.lo) = N3.frac (914285851097233049186983343792447844787211624349389550839772948185833291260943769843099567145334061914625596523218363532230634643197228485233999316412212883531997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt32 : ((122489331563432077087 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1931716523418617571299883926569674783933462930788992737677836736425575395031863296926360831846084493529799160588907258234041180644383173509421509011 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (914285851099943531862001189272881863955730847245042610703446064711735169309001533958352956378973835127984948193049433798943305867716207406433454568401515659089699 : Int) * 500000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G027082TAtanSeries.hi) = N3.frac (914285851099943531862001189272881863955730847245042610703446064711735169309001533958352956378973835127984948193049433798943305867716207406433454568401515659089699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (914285851097233049186983343792447844787211624349389550839772948185833291260943769843099567145334061914625596523218363532230634643197228485233999316412212883531997 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (914285851097233049186983343792447844787211624349389550839772948185833291260943769843099567145334061914625596523218363532230634643197228485233999316412212883531997 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G027082TAtanSeries.lo) = q11EdgeS005G027082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt39 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt40 : (914285851099943531862001189272881863955730847245042610703446064711735169309001533958352956378973835127984948193049433798943305867716207406433454568401515659089699 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (914285851099943531862001189272881863955730847245042610703446064711735169309001533958352956378973835127984948193049433798943305867716207406433454568401515659089699 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G027082TAtanSeries.hi) = q11EdgeS005G027082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G027082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_6f918c70efdb133e : q11EdgeS005G027082TAtanPositive.lo = N3.frac (3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff3b28600ce0abb1 : q11EdgeS005G027082TAtanPositive.hi = N3.frac (3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G027082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082TAtanPositive_exact : atanP q11EdgeS005G027082TAtanMagnitude = q11EdgeS005G027082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082TAtanMagnitude q11EdgeS005G027082TAtanReduced q11EdgeS005G027082TAtanShifted q11EdgeS005G027082TAtanPositive q11EdgeS005G027082TAtanReduced_exact q11EdgeS005G027082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G027082TAtanMagnitude = N3.frac (1578290167) (500000000) := by simp only [q11EdgeS005G027082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082TAtanShifted.lo = N3.frac (914285851097233049186983343792447844787211624349389550839772948185833291260943769843099567145334061914625596523218363532230634643197228485233999316412212883531997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_84827a52983b481d
  have hBridge3 : q11EdgeS005G027082TAtanShifted.hi = N3.frac (914285851099943531862001189272881863955730847245042610703446064711735169309001533958352956378973835127984948193049433798943305867716207406433454568401515659089699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2013b65f6abe92c5
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 500000000 < (1578290167 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (914285851099943531862001189272881863955730847245042610703446064711735169309001533958352956378973835127984948193049433798943305867716207406433454568401515659089699 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082TAtanShifted.hi) = N3.frac (3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (914285851097233049186983343792447844787211624349389550839772948185833291260943769843099567145334061914625596523218363532230634643197228485233999316412212883531997 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082TAtanShifted.lo) = N3.frac (3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082TAtanPositive.lo = N3.frac (3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f918c70efdb133e
  have hBridge46 : q11EdgeS005G027082TAtanPositive.hi = N3.frac (3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ff3b28600ce0abb1
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082TAtanShifted.hi) = q11EdgeS005G027082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082TAtanShifted.lo) = q11EdgeS005G027082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082TAtanValue_exact : atanI q11LiteralS005G027082T = q11EdgeS005G027082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G027082T q11EdgeS005G027082TAtanMagnitude q11EdgeS005G027082TAtanPositive q11EdgeS005G027082TAtanValue q11EdgeS005G027082TAtanMagnitude_exact q11EdgeS005G027082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G027082T = N3.frac (1578290167) (500000000) := by simp only [q11LiteralS005G027082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082TAtanPositive.lo = N3.frac (3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f918c70efdb133e
  have hBridge3 : q11EdgeS005G027082TAtanPositive.hi = N3.frac (3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ff3b28600ce0abb1
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 500000000 ≤ (1578290167 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G027082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt10 : (1389782883571 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1291415481212148641934219792419463335516212144107469200474247644617404148167308515298498815643556137044690574984432557758453735809030431508153126325380391481901056 rfl
  have hInt11 : (3766857706610387201376144349156910522957558206401059322101024077925794901241220355347422355251798227694820528883166528047680981644518851359217950563015118974658781 : Int) * 1099511627776 < ((1389782883571 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1688693064917371987579500555006912503769015384281160829213649195082338274469281856539523806623743003056729596803332973322119750190046005098822873674619608518098943 rfl
  have hBridge12 : (rdn q11EdgeS005G027082TAtanPositive.lo) = N3.frac (1389782883571) 1099511627776 := root129_rdn_cert (1389782883571 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((1389782883573 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1291514169533466098981142679353658750399182417825533612997190075356968800489162261446052563603246712762404489630338487292296081464531842392564075450053384300658687 rfl
  have hInt15 : (3766857706613097684066062737367992145273646031033844261161123332093639929437717603661174456598620952767369993664334094014900753727976657935820273244999803933251363 : Int) * 1099511627776 ≤ (1389782883573 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1688594376596054530532577668072717088886045110563096416690706764342773622147428110391970058664052427339015682157427043788277404534544594214411924549946615699341312 rfl
  have hBridge16 : (rup q11EdgeS005G027082TAtanPositive.hi) = N3.frac (1389782883573) 1099511627776 := root129_rup_cert (1389782883573 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G027082TAtanValue.lo = N3.frac (1389782883571) (1099511627776) := by simp only [q11EdgeS005G027082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G027082TAtanValue.hi = N3.frac (1389782883573) (1099511627776) := by simp only [q11EdgeS005G027082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1389782883571 : Int) * 1099511627776 = (1389782883571 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G027082TAtanPositive.lo) = q11EdgeS005G027082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1389782883573 : Int) * 1099511627776 = (1389782883573 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G027082TAtanPositive.hi) = q11EdgeS005G027082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G027082T : QI := ⟨((1389782883571 : Rat) / 549755813888), ((1389782883573 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082T_exact : smul 2 (atanI q11LiteralS005G027082T) = q11EdgeS005G027082T := by
  exact q11TFromAtan082_exact q11LiteralS005G027082T q11EdgeS005G027082TAtanValue q11EdgeS005G027082T q11EdgeS005G027082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G027082TAtanValue.lo = N3.frac (1389782883571) (1099511627776) := by simp only [q11EdgeS005G027082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G027082TAtanValue.hi = N3.frac (1389782883573) (1099511627776) := by simp only [q11EdgeS005G027082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G027082T.lo = N3.frac (1389782883571) (549755813888) := by simp only [q11EdgeS005G027082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G027082T.hi = N3.frac (1389782883573) (549755813888) := by simp only [q11EdgeS005G027082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1389782883571 : Int) * (549755813888 : Int) = (1389782883571 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G027082TAtanValue.lo) = N3.frac (1389782883571) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1389782883571 : Int) * 549755813888 = (1389782883571 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G027082TAtanValue.lo) = q11EdgeS005G027082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1389782883573 : Int) * (549755813888 : Int) = (1389782883573 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G027082TAtanValue.hi) = N3.frac (1389782883573) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1389782883573 : Int) * 549755813888 = (1389782883573 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G027082TAtanValue.hi) = q11EdgeS005G027082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
