/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.Edges08_08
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

def q11EdgeS005G020082PE : List EV := [q11EdgeS005G020082P00, q11EdgeS005G020082P01, q11EdgeS005G020082P02, q11EdgeS005G020082P03, q11EdgeS005G020082P04, q11EdgeS005G020082P05, q11EdgeS005G020082P06, q11EdgeS005G020082P07, q11EdgeS005G020082P08]
def q11EdgeS005G020082FE : List EV := [q11EdgeS005G020082F00, q11EdgeS005G020082F01, q11EdgeS005G020082F02, q11EdgeS005G020082F03, q11EdgeS005G020082F04]
theorem q11EdgeS005G020082PE_exact : q11PEdges q11EdgeS005G020082X q11EdgeS005G020082Y = q11EdgeS005G020082PE := by
  change [edge (q11EdgeS005G020082X - pinnedEdge 0) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X - pinnedEdge 1) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X - pinnedEdge 2) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X - pinnedEdge 3) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X - pinnedEdge 4) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X - pinnedEdge 5) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X - pinnedEdge 6) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X - pinnedEdge 7) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X - pinnedEdge 8) q11EdgeS005G020082Y] = q11EdgeS005G020082PE
  rw [q11EdgeS005G020082P00_exact, q11EdgeS005G020082P01_exact, q11EdgeS005G020082P02_exact, q11EdgeS005G020082P03_exact, q11EdgeS005G020082P04_exact, q11EdgeS005G020082P05_exact, q11EdgeS005G020082P06_exact, q11EdgeS005G020082P07_exact, q11EdgeS005G020082P08_exact]
  rfl
theorem q11EdgeS005G020082FE_exact : q11FEdges q11EdgeS005G020082X q11EdgeS005G020082Y = q11EdgeS005G020082FE := by
  change [edge (q11EdgeS005G020082X + frequencyEdge 0) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X + frequencyEdge 1) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X + frequencyEdge 2) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X + frequencyEdge 3) q11EdgeS005G020082Y, edge (q11EdgeS005G020082X + frequencyEdge 4) q11EdgeS005G020082Y] = q11EdgeS005G020082FE
  rw [q11EdgeS005G020082F00_exact, q11EdgeS005G020082F01_exact, q11EdgeS005G020082F02_exact, q11EdgeS005G020082F03_exact, q11EdgeS005G020082F04_exact]
  rfl
def q11EdgeS005G020082W : QI := ⟨((-6787652201001718840138583130499265647859242384063903 : Rat) / 2373060818098051362607595520000000000000000000000000), ((-27150608790619175294320030859485467814676474662432153 : Rat) / 9492243272392205450430382080000000000000000000000000)⟩
def q11EdgeS005G020082D : QI := ⟨((9299241168655689129776829865387882471005110219 : Rat) / 3240019036976539460413570416640000000000000000), ((27897723543914948840917576133949495729265095503 : Rat) / 9720057110929618381240711249920000000000000000)⟩
theorem q11EdgeS005G020082WCore_exact : q11WIcore q11EdgeS005G020082X q11EdgeS005G020082PE q11EdgeS005G020082FE q11EdgeS005G020082E0 q11EdgeS005G020082E2 q11LiteralS005G020082FS48 = q11EdgeS005G020082W := by
  exact q11WICore082_exact q11EdgeS005G020082X q11EdgeS005G020082PE q11EdgeS005G020082FE q11EdgeS005G020082E0 q11EdgeS005G020082E2 q11LiteralS005G020082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G020082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G020082X = (Li2Lean.P0.Q11Data.N3.frac (9242148974435256772601) (23574241182188703245000)) := by unfold q11EdgeS005G020082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G020082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-303500431) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (-9712013789) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G020082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1235762919) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-308940729) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G020082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (473223355) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (7571573683) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G020082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1788522851) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (14308182811) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G020082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1048577667) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (4194310669) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G020082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13163352287) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6581676145) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G020082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (527398433) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (2109593735) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G020082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17295219753) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-2161902445) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G020082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11395928879) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-5697964439) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G020082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (27438589555) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (54877179113) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G020082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (617871671639) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (154467917911) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G020082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1650047080021) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (825023540013) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G020082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1515096936887) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (757548468445) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G020082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (73118597577) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (146237195155) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G020082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-16460538205) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-16460538201) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G020082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-403914933909) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-25244683369) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G020082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-70085851781) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-280343407043) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G020082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((-303500431 : Int) * (137438953472) - (-5697964439) * (34359738368)) * (137438953472) = (4483962715) * (34359738368) * (137438953472) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (-303500431) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (-5697964439) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (4483962715) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((-9712013789 : Int) * (274877906944) - (-11395928879) * (1099511627776)) * (1099511627776) = (35871701727) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (-9712013789) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-11395928879) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (35871701727) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4483962715) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (35871701727) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-16460538205 : Int) * (68719476736) - (-25244683369) * (1099511627776)) * (1099511627776) = (387454395699) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-16460538205) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-25244683369) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (387454395699) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-16460538201 : Int) * (1099511627776) - (-403914933909) * (1099511627776)) * (274877906944) = (96863598927) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-16460538201) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-403914933909) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (96863598927) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082E0.g q11EdgeS005G020082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (387454395699) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (96863598927) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((4483962715 : Int) * (1099511627776) + (387454395699) * (137438953472)) * (1099511627776) = (423326097419) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (4483962715) (137438953472)) + (Li2Lean.P0.Q11Data.N3.frac (387454395699) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (423326097419) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((35871701727 : Int) * (274877906944) + (96863598927) * (1099511627776)) * (1099511627776) = (423326097435) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (35871701727) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (96863598927) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (423326097435) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082E0.g q11EdgeS005G020082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (423326097419) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (423326097435) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (12359691760927350846914560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((9242148974435256772601 : Int) * (1257187716482548928405104471)) * (12359691760927350846914560000000000000000000000000) = (11619116164561791935593851001531139540341695399071) * (23574241182188703245000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (9242148974435256772601) (23574241182188703245000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11619116164561791935593851001531139540341695399071) (12359691760927350846914560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (1544961470115918855864320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((9242148974435256772601 : Int) * (157148464642155793327314923)) * (1544961470115918855864320000000000000000000000000) = (1452389521326575375987546754754020866602124824723) * (23574241182188703245000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (9242148974435256772601) (23574241182188703245000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1452389521326575375987546754754020866602124824723) (1544961470115918855864320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (23574241182188703245000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (23574241182188703245000) ≤ (9242148974435256772601) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (9242148974435256772601) (23574241182188703245000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G020082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11619116164561791935593851001531139540341695399071) (12359691760927350846914560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1452389521326575375987546754754020866602124824723) (1544961470115918855864320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((27438589555 : Int) * (1099511627776) - (-16460538201) * (549755813888)) * (1099511627776) = (71337717311) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (27438589555) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-16460538201) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (71337717311) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((54877179113 : Int) * (1099511627776) - (-16460538205) * (1099511627776)) * (549755813888) = (35668858659) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (54877179113) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-16460538205) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (35668858659) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F00.g q11EdgeS005G020082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (71337717311) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (35668858659) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (12359691760927350846914560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (12359691760927350846914560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((11619116164561791935593851001531139540341695399071 : Int) * (1099511627776) + (71337717311) * (12359691760927350846914560000000000000000000000000)) * (12359691760927350846914560000000000000000000000000) = (12421028736123754139739987463835731672910054774071) * (12359691760927350846914560000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (11619116164561791935593851001531139540341695399071) (12359691760927350846914560000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (71337717311) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12421028736123754139739987463835731672910054774071) (12359691760927350846914560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (1544961470115918855864320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (1544961470115918855864320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1452389521326575375987546754754020866602124824723 : Int) * (549755813888) + (35668858659) * (1544961470115918855864320000000000000000000000000)) * (1544961470115918855864320000000000000000000000000) = (1552628592781656591406410009355380233972730293473) * (1544961470115918855864320000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1452389521326575375987546754754020866602124824723) (1544961470115918855864320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (35668858659) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1552628592781656591406410009355380233972730293473) (1544961470115918855864320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G020082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F00.g q11EdgeS005G020082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12421028736123754139739987463835731672910054774071) (12359691760927350846914560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1552628592781656591406410009355380233972730293473) (1544961470115918855864320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (12359691760927350846914560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (12359691760927350846914560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((12421028736123754139739987463835731672910054774071 : Int) * (2000000000000000000000) + (1693147180559945309417) * (12359691760927350846914560000000000000000000000000)) * (12359691760927350846914560000000000000000000000000) = (22884417364925818989087592476722976822391260534071) * (12359691760927350846914560000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (12421028736123754139739987463835731672910054774071) (12359691760927350846914560000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (22884417364925818989087592476722976822391260534071) (12359691760927350846914560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (1544961470115918855864320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (1544961470115918855864320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((1552628592781656591406410009355380233972730293473 : Int) * (1000000000000000000000) + (846573590279972654709) * (1544961470115918855864320000000000000000000000000)) * (1544961470115918855864320000000000000000000000000) = (2860552171381914697575633116701343837085813173473) * (1544961470115918855864320000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (1552628592781656591406410009355380233972730293473) (1544961470115918855864320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2860552171381914697575633116701343837085813173473) (1544961470115918855864320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G020082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F00.g q11EdgeS005G020082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22884417364925818989087592476722976822391260534071) (12359691760927350846914560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2860552171381914697575633116701343837085813173473) (1544961470115918855864320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((-303500431 : Int) * (274877906944) - (-308940729) * (34359738368)) * (274877906944) = (-2119062719) * (34359738368) * (274877906944) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (-303500431) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (-308940729) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-2119062719) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((-9712013789 : Int) * (1099511627776) - (-1235762919) * (1099511627776)) * (549755813888) = (-4238125435) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (-9712013789) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-1235762919) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4238125435) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2119062719) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-4238125435) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-2119062719)) * (25769803776000000000000) = (-14833439033) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2119062719) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-14833439033) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-4238125435)) * (10307921510400000000000) = (-5933375609) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4238125435) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-5933375609) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14833439033) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5933375609) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0221 : ((-1235762919 : Int) * (1099511627776) - (7571573683) * (1099511627776)) * (549755813888) = (-4403668301) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (-1235762919) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (7571573683) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4403668301) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((-308940729 : Int) * (68719476736) - (473223355) * (274877906944)) * (274877906944) = (-2201834149) * (274877906944) * (68719476736) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (-308940729) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (473223355) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-2201834149) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4403668301) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-2201834149) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-4403668301)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-4403668301) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-2201834149)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-2201834149) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0273 : ((473223355 : Int) * (1099511627776) - (14308182811) * (68719476736)) * (1099511627776) = (-6736609131) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (473223355) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (14308182811) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-6736609131) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((7571573683 : Int) * (137438953472) - (1788522851) * (1099511627776)) * (1099511627776) = (-6736609125) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (7571573683) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1788522851) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-6736609125) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6736609131) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-6736609125) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-6736609131)) * (5497558138880000000000) = (-9674009307092665381) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-6736609131) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-9674009307092665381) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (43980465111040000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-6736609125)) * (43980465111040000000) = (-77392074387811623) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-6736609125) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-77392074387811623) (43980465111040000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9674009307092665381) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (-77392074387811623) (43980465111040000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((1788522851 : Int) * (274877906944) - (4194310669) * (137438953472)) * (274877906944) = (-617264967) * (137438953472) * (274877906944) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (1788522851) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (4194310669) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-617264967) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((14308182811 : Int) * (68719476736) - (1048577667) * (1099511627776)) * (1099511627776) = (-2469059861) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (14308182811) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1048577667) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-2469059861) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-617264967) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-2469059861) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-617264967)) * (34359738368000000000000) = (-42578759348683915181) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-617264967) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-42578759348683915181) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-2469059861)) * (412316860416000000000000) = (-510945110735633040469) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2469059861) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-510945110735633040469) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-42578759348683915181) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-510945110735633040469) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((1048577667 : Int) * (549755813888) - (6581676145) * (68719476736)) * (549755813888) = (1806945191) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (1048577667) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (6581676145) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1806945191) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((4194310669 : Int) * (1099511627776) - (13163352287) * (274877906944)) * (1099511627776) = (3613890389) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (4194310669) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (13163352287) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3613890389) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1806945191) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (3613890389) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (1806945191)) * (4123168604160000000000) = (9426984550310977867) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1806945191) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (9426984550310977867) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (3613890389)) * (8246337208320000000000) = (18853969137141542593) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (3613890389) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (18853969137141542593) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9426984550310977867) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (18853969137141542593) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0429 : ((13163352287 : Int) * (1099511627776) - (2109593735) * (1099511627776)) * (137438953472) = (1381719819) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (13163352287) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2109593735) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1381719819) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((6581676145 : Int) * (274877906944) - (527398433) * (549755813888)) * (549755813888) = (5526879279) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (6581676145) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (527398433) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (5526879279) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1381719819) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (5526879279) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (1381719819)) * (4294967296000000000000) = (37036862281450780963) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1381719819) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (37036862281450780963) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (5526879279)) * (17179869184000000000000) = (148147449206217825383) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5526879279) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (148147449206217825383) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (37036862281450780963) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (148147449206217825383) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((527398433 : Int) * (137438953472) - (-2161902445) * (274877906944)) * (274877906944) = (4851203323) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (527398433) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-2161902445) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (4851203323) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((2109593735 : Int) * (1099511627776) - (-17295219753) * (1099511627776)) * (68719476736) = (1212800843) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (2109593735) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-17295219753) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1212800843) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4851203323) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1212800843) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (4851203323)) * (25769803776000000000000) = (454800311526398796677) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4851203323) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (454800311526398796677) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (1212800843)) * (6442450944000000000000) = (113700079030037199157) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1212800843) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (113700079030037199157) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (454800311526398796677) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (113700079030037199157) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-17295219753 : Int) * (137438953472) - (-5697964439) * (1099511627776)) * (1099511627776) = (28288495759) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-17295219753) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-5697964439) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (28288495759) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-2161902445 : Int) * (274877906944) - (-11395928879) * (137438953472)) * (274877906944) = (7072123989) * (137438953472) * (274877906944) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-2161902445) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-11395928879) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (7072123989) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P07.g q11EdgeS005G020082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28288495759) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (7072123989) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (28288495759)) * (103079215104000000000000) = (2652046477377961504241) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (28288495759) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2652046477377961504241) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (7072123989)) * (8589934592000000000000) = (221003874653892625337) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (7072123989) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (221003874653892625337) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P07.g q11EdgeS005G020082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2652046477377961504241) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (221003874653892625337) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0577 : ((617871671639 : Int) * (1099511627776) - (54877179113) * (1099511627776)) * (549755813888) = (281497246263) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (617871671639) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (54877179113) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (281497246263) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((154467917911 : Int) * (549755813888) - (27438589555) * (274877906944)) * (549755813888) = (281497246267) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (154467917911) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (27438589555) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (281497246267) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (281497246263) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (281497246267) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (281497246263)) * (34359738368000000000000) = (13691007112422288538011) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (281497246263) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (13691007112422288538011) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (281497246267)) * (103079215104000000000000) = (41073021337850502177197) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (281497246267) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (41073021337850502177197) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13691007112422288538011) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41073021337850502177197) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((1650047080021 : Int) * (274877906944) - (154467917911) * (1099511627776)) * (1099511627776) = (1032175408377) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1650047080021) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (154467917911) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1032175408377) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((825023540013 : Int) * (1099511627776) - (617871671639) * (549755813888)) * (1099511627776) = (1032175408387) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (825023540013) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (617871671639) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1032175408387) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F02.g q11EdgeS005G020082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1032175408377) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1032175408387) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (1032175408377)) * (109951162777600000000000) = (22435319116604004708679) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1032175408377) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (22435319116604004708679) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (1032175408387)) * (329853488332800000000000) = (67305957350464092801847) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1032175408387) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (67305957350464092801847) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F02.g q11EdgeS005G020082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22435319116604004708679) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (67305957350464092801847) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0663 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((1515096936887 : Int) * (549755813888) - (825023540013) * (549755813888)) * (274877906944) = (345036698437) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1515096936887) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (825023540013) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (345036698437) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((757548468445 : Int) * (1099511627776) - (1650047080021) * (274877906944)) * (1099511627776) = (1380146793759) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (757548468445) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1650047080021) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1380146793759) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F03.g q11EdgeS005G020082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (345036698437) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1380146793759) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (345036698437)) * (137438953472000000000000) = (769148420575010165393) * (500000000000) * (274877906944) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (345036698437) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (769148420575010165393) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1380146793759)) * (549755813888000000000000) = (3076593682324561626051) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1380146793759) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3076593682324561626051) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F03.g q11EdgeS005G020082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (769148420575010165393) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3076593682324561626051) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((73118597577 : Int) * (274877906944) - (757548468445) * (17179869184)) * (274877906944) = (412349092787) * (17179869184) * (274877906944) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (73118597577) (17179869184)) - (Li2Lean.P0.Q11Data.N3.frac (757548468445) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (412349092787) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((146237195155 : Int) * (549755813888) - (1515096936887) * (34359738368)) * (549755813888) = (824698185593) * (34359738368) * (549755813888) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (146237195155) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (1515096936887) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (824698185593) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F04.g q11EdgeS005G020082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (412349092787) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (824698185593) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (412349092787)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (412349092787) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (824698185593)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (824698185593) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F04.g q11EdgeS005G020082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (1544961470115918855864320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (772480735057959427932160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((423326097419 : Int) * (1544961470115918855864320000000000000000000000000) - (2860552171381914697575633116701343837085813173473) * (1099511627776)) * (772480735057959427932160000000000000000000000000) = (-1132861081936156292476264289349217803628966157049) * (1099511627776) * (1544961470115918855864320000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (423326097419) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2860552171381914697575633116701343837085813173473) (1544961470115918855864320000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1132861081936156292476264289349217803628966157049) (772480735057959427932160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (12359691760927350846914560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (12359691760927350846914560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((423326097435 : Int) * (12359691760927350846914560000000000000000000000000) - (22884417364925818989087592476722976822391260534071) * (1099511627776)) * (12359691760927350846914560000000000000000000000000) = (-18125777304669144901348997145256778854861963659071) * (1099511627776) * (12359691760927350846914560000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (423326097435) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (22884417364925818989087592476722976822391260534071) (12359691760927350846914560000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-18125777304669144901348997145256778854861963659071) (12359691760927350846914560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082E0.g q11EdgeS005G020082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G020082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F00.g q11EdgeS005G020082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1132861081936156292476264289349217803628966157049) (772480735057959427932160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-18125777304669144901348997145256778854861963659071) (12359691760927350846914560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (25769803776000000000000) + (-14833439033) * (1)) * (25769803776000000000000) = (-14833439033) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-14833439033) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-14833439033) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (10307921510400000000000) + (-5933375609) * (1)) * (10307921510400000000000) = (-5933375609) * (1) * (10307921510400000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-5933375609) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5933375609) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14833439033) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5933375609) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-14833439033 : Int) * (1) + (0) * (25769803776000000000000)) * (25769803776000000000000) = (-14833439033) * (25769803776000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-14833439033) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-14833439033) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-5933375609 : Int) * (1) + (0) * (10307921510400000000000)) * (10307921510400000000000) = (-5933375609) * (10307921510400000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-5933375609) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-5933375609) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14833439033) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5933375609) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-14833439033 : Int) * (5497558138880000000000) + (-9674009307092665381) * (25769803776000000000000)) * (412316860416000000000000) = (-725550698269284928103) * (25769803776000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-14833439033) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-9674009307092665381) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-725550698269284928103) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (43980465111040000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-5933375609 : Int) * (43980465111040000000) + (-77392074387811623) * (10307921510400000000000)) * (82463372083200000000000) = (-145110139524613797997) * (10307921510400000000000) * (43980465111040000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-5933375609) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-77392074387811623) (43980465111040000000)) = (Li2Lean.P0.Q11Data.N3.frac (-145110139524613797997) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-725550698269284928103) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-145110139524613797997) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-725550698269284928103 : Int) * (34359738368000000000000) + (-42578759348683915181) * (412316860416000000000000)) * (16492674416640000000000) = (-49459832418139676411) * (412316860416000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-725550698269284928103) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-42578759348683915181) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-49459832418139676411) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-145110139524613797997 : Int) * (412316860416000000000000) + (-510945110735633040469) * (82463372083200000000000)) * (68719476736000000000000) = (-206082634726450338409) * (82463372083200000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-145110139524613797997) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-510945110735633040469) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-206082634726450338409) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-49459832418139676411) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (-206082634726450338409) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-49459832418139676411 : Int) * (4123168604160000000000) + (9426984550310977867) * (16492674416640000000000)) * (16492674416640000000000) = (-11751894216895764943) * (16492674416640000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-49459832418139676411) (16492674416640000000000)) + (Li2Lean.P0.Q11Data.N3.frac (9426984550310977867) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11751894216895764943) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-206082634726450338409 : Int) * (8246337208320000000000) + (18853969137141542593) * (68719476736000000000000)) * (103079215104000000000000) = (-73449337875406225201) * (68719476736000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-206082634726450338409) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (18853969137141542593) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-73449337875406225201) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11751894216895764943) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (-73449337875406225201) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-11751894216895764943 : Int) * (4294967296000000000000) + (37036862281450780963) * (16492674416640000000000)) * (412316860416000000000000) = (3261741423596880848873) * (16492674416640000000000) * (4294967296000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-11751894216895764943) (16492674416640000000000)) + (Li2Lean.P0.Q11Data.N3.frac (37036862281450780963) (4294967296000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3261741423596880848873) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-73449337875406225201 : Int) * (17179869184000000000000) + (148147449206217825383) * (103079215104000000000000)) * (103079215104000000000000) = (815435357361900727097) * (103079215104000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-73449337875406225201) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (148147449206217825383) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (815435357361900727097) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3261741423596880848873) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (815435357361900727097) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((3261741423596880848873 : Int) * (25769803776000000000000) + (454800311526398796677) * (412316860416000000000000)) * (82463372083200000000000) = (2107709281603852319141) * (412316860416000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (3261741423596880848873) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (454800311526398796677) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2107709281603852319141) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((815435357361900727097 : Int) * (6442450944000000000000) + (113700079030037199157) * (103079215104000000000000)) * (34359738368000000000000) = (878212207280831971203) * (103079215104000000000000) * (6442450944000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (815435357361900727097) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (113700079030037199157) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (878212207280831971203) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2107709281603852319141) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (878212207280831971203) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((2107709281603852319141 : Int) * (103079215104000000000000) + (2652046477377961504241) * (82463372083200000000000)) * (137438953472000000000000) = (7048910772510369204223) * (82463372083200000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (2107709281603852319141) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2652046477377961504241) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7048910772510369204223) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((878212207280831971203 : Int) * (8589934592000000000000) + (221003874653892625337) * (34359738368000000000000)) * (34359738368000000000000) = (1762227705896402472551) * (34359738368000000000000) * (8589934592000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (878212207280831971203) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (221003874653892625337) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1762227705896402472551) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P07.g q11EdgeS005G020082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7048910772510369204223) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1762227705896402472551) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (7048910772510369204223)) * (68719476736000000000000) = (7048910772510369204223) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (7048910772510369204223) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7048910772510369204223) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (1762227705896402472551)) * (17179869184000000000000) = (1762227705896402472551) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1762227705896402472551) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1762227705896402472551) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P07.g q11EdgeS005G020082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7048910772510369204223) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1762227705896402472551) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (772480735057959427932160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (98877534087418806775316480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-1132861081936156292476264289349217803628966157049 : Int) * (17179869184000000000000) - (1762227705896402472551) * (772480735057959427932160000000000000000000000000)) * (98877534087418806775316480000000000000000000000000) = (-155148596651093848571871488601074487538334572399147) * (772480735057959427932160000000000000000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-1132861081936156292476264289349217803628966157049) (772480735057959427932160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1762227705896402472551) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-155148596651093848571871488601074487538334572399147) (98877534087418806775316480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (12359691760927350846914560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (395510136349675227101265920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-18125777304669144901348997145256778854861963659071 : Int) * (68719476736000000000000) - (7048910772510369204223) * (12359691760927350846914560000000000000000000000000)) * (395510136349675227101265920000000000000000000000000) = (-620594386108516038101152913134684439909204663262147) * (12359691760927350846914560000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-18125777304669144901348997145256778854861963659071) (12359691760927350846914560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (7048910772510369204223) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-620594386108516038101152913134684439909204663262147) (395510136349675227101265920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082E0.g q11EdgeS005G020082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G020082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F00.g q11EdgeS005G020082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P07.g q11EdgeS005G020082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-155148596651093848571871488601074487538334572399147) (98877534087418806775316480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-620594386108516038101152913134684439909204663262147) (395510136349675227101265920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (34359738368000000000000) + (13691007112422288538011) * (1)) * (34359738368000000000000) = (13691007112422288538011) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (13691007112422288538011) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (13691007112422288538011) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (103079215104000000000000) + (41073021337850502177197) * (1)) * (103079215104000000000000) = (41073021337850502177197) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (41073021337850502177197) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41073021337850502177197) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13691007112422288538011) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41073021337850502177197) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((13691007112422288538011 : Int) * (109951162777600000000000) + (22435319116604004708679) * (34359738368000000000000)) * (549755813888000000000000) = (331232709381776640151571) * (34359738368000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (13691007112422288538011) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (22435319116604004708679) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (331232709381776640151571) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((41073021337850502177197 : Int) * (329853488332800000000000) + (67305957350464092801847) * (103079215104000000000000)) * (1649267441664000000000000) = (993698128157928498844387) * (103079215104000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (41073021337850502177197) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (67305957350464092801847) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (993698128157928498844387) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F02.g q11EdgeS005G020082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (331232709381776640151571) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (993698128157928498844387) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((331232709381776640151571 : Int) * (137438953472000000000000) + (769148420575010165393) * (549755813888000000000000)) * (549755813888000000000000) = (334309303064076680813143) * (549755813888000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (331232709381776640151571) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (769148420575010165393) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (334309303064076680813143) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((993698128157928498844387 : Int) * (549755813888000000000000) + (3076593682324561626051) * (1649267441664000000000000)) * (82463372083200000000000) = (50146395460245109186127) * (1649267441664000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (993698128157928498844387) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3076593682324561626051) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (50146395460245109186127) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F02.g q11EdgeS005G020082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F03.g q11EdgeS005G020082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (334309303064076680813143) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (50146395460245109186127) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((334309303064076680813143 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (334309303064076680813143) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (334309303064076680813143) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (334309303064076680813143) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((50146395460245109186127 : Int) * (1) + (0) * (82463372083200000000000)) * (82463372083200000000000) = (50146395460245109186127) * (82463372083200000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (50146395460245109186127) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (50146395460245109186127) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F02.g q11EdgeS005G020082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F03.g q11EdgeS005G020082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F04.g q11EdgeS005G020082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (334309303064076680813143) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (50146395460245109186127) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (98877534087418806775316480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (2373060818098051362607595520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-155148596651093848571871488601074487538334572399147 : Int) * (82463372083200000000000) - (50146395460245109186127) * (98877534087418806775316480000000000000000000000000)) * (2373060818098051362607595520000000000000000000000000) = (-5166636657757637722582927380577295847748783399688903) * (98877534087418806775316480000000000000000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-155148596651093848571871488601074487538334572399147) (98877534087418806775316480000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (50146395460245109186127) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5166636657757637722582927380577295847748783399688903) (2373060818098051362607595520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (395510136349675227101265920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (3164081090797401816810127360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-620594386108516038101152913134684439909204663262147 : Int) * (549755813888000000000000) - (334309303064076680813143) * (395510136349675227101265920000000000000000000000000)) * (3164081090797401816810127360000000000000000000000000) = (-6888848873018997573352422687414705822679163429144051) * (395510136349675227101265920000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-620594386108516038101152913134684439909204663262147) (395510136349675227101265920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (334309303064076680813143) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6888848873018997573352422687414705822679163429144051) (3164081090797401816810127360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082E0.g q11EdgeS005G020082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G020082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F00.g q11EdgeS005G020082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P07.g q11EdgeS005G020082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F02.g q11EdgeS005G020082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F03.g q11EdgeS005G020082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F04.g q11EdgeS005G020082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5166636657757637722582927380577295847748783399688903) (2373060818098051362607595520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6888848873018997573352422687414705822679163429144051) (3164081090797401816810127360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-280343407043) * (51539607552000000000000)) * (51539607552000000000000) = (17603110775566083314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-280343407043) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17603110775566083314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (274877906944) - (-70085851781) * (103079215104000000000000)) * (103079215104000000000000) = (35206221558810469454039) * (103079215104000000000000) * (274877906944) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-70085851781) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (35206221558810469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G020082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17603110775566083314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (35206221558810469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (17603110775566083314171)) * (25769803776000000000000) = (17603110775566083314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17603110775566083314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17603110775566083314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (35206221558810469454039)) * (51539607552000000000000) = (35206221558810469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (35206221558810469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (35206221558810469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G020082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17603110775566083314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (35206221558810469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (2373060818098051362607595520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (2373060818098051362607595520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-5166636657757637722582927380577295847748783399688903 : Int) * (51539607552000000000000) - (35206221558810469454039) * (2373060818098051362607595520000000000000000000000000)) * (2373060818098051362607595520000000000000000000000000) = (-6787652201001718840138583130499265647859242384063903) * (2373060818098051362607595520000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-5166636657757637722582927380577295847748783399688903) (2373060818098051362607595520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (35206221558810469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6787652201001718840138583130499265647859242384063903) (2373060818098051362607595520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (3164081090797401816810127360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (9492243272392205450430382080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-6888848873018997573352422687414705822679163429144051 : Int) * (25769803776000000000000) - (17603110775566083314171) * (3164081090797401816810127360000000000000000000000000)) * (9492243272392205450430382080000000000000000000000000) = (-27150608790619175294320030859485467814676474662432153) * (3164081090797401816810127360000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-6888848873018997573352422687414705822679163429144051) (3164081090797401816810127360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17603110775566083314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-27150608790619175294320030859485467814676474662432153) (9492243272392205450430382080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082E0.g q11EdgeS005G020082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G020082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F00.g q11EdgeS005G020082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P07.g q11EdgeS005G020082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F02.g q11EdgeS005G020082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F03.g q11EdgeS005G020082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F04.g q11EdgeS005G020082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G020082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6787652201001718840138583130499265647859242384063903) (2373060818098051362607595520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-27150608790619175294320030859485467814676474662432153) (9492243272392205450430382080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G020082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6787652201001718840138583130499265647859242384063903) (2373060818098051362607595520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-27150608790619175294320030859485467814676474662432153) (9492243272392205450430382080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G020082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082E0.g q11EdgeS005G020082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G020082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F00.g q11EdgeS005G020082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P07.g q11EdgeS005G020082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F02.g q11EdgeS005G020082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F03.g q11EdgeS005G020082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F04.g q11EdgeS005G020082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G020082FS48.v))) q11EdgeS005G020082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082E0.g q11EdgeS005G020082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G020082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F00.g q11EdgeS005G020082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P00.g q11EdgeS005G020082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P01.g q11EdgeS005G020082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P02.g q11EdgeS005G020082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P03.g q11EdgeS005G020082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P04.g q11EdgeS005G020082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P05.g q11EdgeS005G020082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P06.g q11EdgeS005G020082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082P07.g q11EdgeS005G020082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F01.g q11EdgeS005G020082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F02.g q11EdgeS005G020082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F03.g q11EdgeS005G020082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G020082F04.g q11EdgeS005G020082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G020082FS48.v))) = q11EdgeS005G020082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G020082DCore_exact : q11DIcore q11EdgeS005G020082Xp q11EdgeS005G020082Yp q11EdgeS005G020082PE q11EdgeS005G020082FE q11EdgeS005G020082E0 q11EdgeS005G020082E2 q11LiteralS005G020082FS48 = q11EdgeS005G020082D := by
  refine q11DICore082_exact q11EdgeS005G020082Xp q11EdgeS005G020082Yp q11EdgeS005G020082PE q11EdgeS005G020082FE q11EdgeS005G020082E0 q11EdgeS005G020082E2 q11LiteralS005G020082FS48 q11EdgeGlobals082L11 q11EdgeS005G020082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G020082Xp = N3.frac (-4927575901786200000) (4714848236437740649) := by simp only [q11EdgeS005G020082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G020082Yp = N3.frac (-621700246144242608621) (942969647287548129800) := by simp only [q11EdgeS005G020082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G020082FS48.c0 = N3.frac (-81150297937188613714596254324953919887615273811931839415060071772460473061360974035655267774591409928228752122800055985054783063787652240289693103137815346574843854195730334627814650403739081873691536017818506190709980736335770024376450337751475167460569296127567379885453588979109122575105772357981333669572129628553537444774256979821976528134142497095047099161180086715691848565635274616508458770384213220718714401925779561789967084806345716037574783325398284563635601319755157077434170619953561421905209034352298686108074321074539186765128058692857299363668320822032875723769086251120091117975544859942882042674804560938945569321277376229714460187371435739791616508359382759449307201676584198316594670180624849551091431321057760363205275094019840257367245930441210229009983346220533812781994963990815898944313477631575044418008492457769105111989776831983534829984738996461675251428375787971199) (212055951602997380596966407188965063106179185803035109324991264093995030151688861271886400961417960229394128748387114033484306649512216378535796059204388249447017216585903568222138818516590607497847588141045478084933734534625218678695961813313526445381675083976515446151133026249650736687352508002020224086580031259867969201371772553523312477025839864619964119478233950180919284513709051180736889185963370382081937228809069704647940171915049105010305246228300309440219612107141568831033361367083571971940892507132885082165349395774359842766750464841004622555247883904510738215665375705126572231447172279122117624407564402656203798748169732258145331938474515987878332412935493655744747413000010504191164563172678357704765906901961598194946373864201319864138374810858141425126007443764448489330869691766004644491753088158787125486206946024982520962171762344224481949793762849268116748571624212028801) := by simp only [q11LiteralS005G020082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G020082FS48.c1 = N3.frac (975518334798972531611651196924768451418278131373071177497489826927874503519532459573822623905430609710861548579025319513166271239460770741528554431669385637630628985031808433901734849790552690671651293841269014542757708664431753468878933708808990585861139443384427445542276272003933911688357052721070513753351829079495596600859894368133754619563135855592193990523248861099177838879007000087575356626001867971535522294420452348931953331394941168276896658519593042836801100898170033459189550118195960809474278916675913283783631242554517682615909506621578672039749610840157977973297841144800643777305906180276196047852857666793819349755516486725170366607952566427839146148698619185227074741837218069686704240796133548827858073081446136885196294640949116846014947402510191185591653979018412308954540550304251233216264967754530057309430999492376500953621338367999565394218801472392605332103773626036007018397363043568151) (999811629441519082099236355613965728965893447245781161350714387154690233967292821489977164544556692457402385149161047241012861140390171776862299443564250538052168435042588588600743856835046185080940664537074860880472427562884163285544462532003934273786221023091863220679431910371228994482320605364350734915518597861198327256124923096693096825041753652445005371214059812422934840173872512796377688619596854977078355191993095851476525390186033661978481620095127537414554565217223228511578633773719242721963248565756716722949598904099884728516076923740045969223009343259249493575424868783587738770156222303146079312700240488082501677112331045106198021082587805375470215658245273208053432594449751304574878482571870714168702268319592244669521944295159150725816699760865865760004177348324122564646796471415575197457829993469844238456535153160012719990612375357315195207033549464065621308835692536266394981602636956431849) := by simp only [q11LiteralS005G020082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G020082FS48.s0 = N3.frac (-195914154044464813842362873629802714528237023505564230702534751928550289430369916714745687974458664084903730664923986995033841142655277993431215349425698028644022261410553985713992739861262897333552359303201444083372016108759196154447440471574881097327983740931608061239120012088384283120644765543859635526527518873309948158527960343902840092319710922547137293540040417152819163474357704068841609196136501209410305993153600811174652376385069456785315458241761081034784608315086052062364843421157842360145244044098023789453661149894627290152754128426744836313792275774638165410615393275252205415866175800386543638468931109920619579508784616936776177381750414257838254715273709401298906350161436283559082403053848086416997589771342033985479956723293798626582614697357263916600324228115305551092634940840299070885496587902134252841279718135681750089756512923211008491241508004409860760450528000000000) (212055951602997380596966407188965063106179185803035109324991264093995030151688861271886400961417960229394128748387114033484306649512216378535796059204388249447017216585903568222138818516590607497847588141045478084933734534625218678695961813313526445381675083976515446151133026249650736687352508002020224086580031259867969201371772553523312477025839864619964119478233950180919284513709051180736889185963370382081937228809069704647940171915049105010305246228300309440219612107141568831033361367083571971940892507132885082165349395774359842766750464841004622555247883904510738215665375705126572231447172279122117624407564402656203798748169732258145331938474515987878332412935493655744747413000010504191164563172678357704765906901961598194946373864201319864138374810858141425126007443764448489330869691766004644491753088158787125486206946024982520962171762344224481949793762849268116748571624212028801) := by simp only [q11LiteralS005G020082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G020082FS48.s1 = N3.frac (219059975434914180202831459614776595589939130635378703060929293184353740967740730896580868288818489453588706063914394561604655585221820781940548602222430520582700125143407091960096493750807577174605759824147335422374253669828722798408486529570461405618479897647288721085209762964863849567352879774521027448816737966706496201916300807542274104576752038849511977819049333121200469800192918345309463176549350597989793200082839341869314826756584235853678820770630808009669837717515349805444288060894824651125983341730231423764201895824427891652346044342911142546892056685824952288263138659501049417885744157277282401460413504002379187747691075568140327423691345727837313968731251208005913303008020343248791430359724312110877114900617137128979243665791630635417563028834790160702001047098276872856567723702195037853493959966746519400321959208139200799882857101438362574174154794752006128034687021875935985344186000000000) (999811629441519082099236355613965728965893447245781161350714387154690233967292821489977164544556692457402385149161047241012861140390171776862299443564250538052168435042588588600743856835046185080940664537074860880472427562884163285544462532003934273786221023091863220679431910371228994482320605364350734915518597861198327256124923096693096825041753652445005371214059812422934840173872512796377688619596854977078355191993095851476525390186033661978481620095127537414554565217223228511578633773719242721963248565756716722949598904099884728516076923740045969223009343259249493575424868783587738770156222303146079312700240488082501677112331045106198021082587805375470215658245273208053432594449751304574878482571870714168702268319592244669521944295159150725816699760865865760004177348324122564646796471415575197457829993469844238456535153160012719990612375357315195207033549464065621308835692536266394981602636956431849) := by simp only [q11LiteralS005G020082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G020082FS48.v.lo = N3.frac (-70085851781) (274877906944) := by simp only [q11LiteralS005G020082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G020082FS48.v.hi = N3.frac (-280343407043) (1099511627776) := by simp only [q11LiteralS005G020082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G020082FS48.d.lo = N3.frac (38762528619) (274877906944) := by simp only [q11LiteralS005G020082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G020082FS48.d.hi = N3.frac (155050115333) (1099511627776) := by simp only [q11LiteralS005G020082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G020082P00.g.lo = N3.frac (-303500431) (34359738368) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G020082P00.g.hi = N3.frac (-9712013789) (1099511627776) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G020082P00.l.lo = N3.frac (-15012391737) (274877906944) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G020082P00.l.hi = N3.frac (-60049566947) (1099511627776) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G020082P00.a.lo = N3.frac (165571431195) (1099511627776) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G020082P00.a.hi = N3.frac (165571431197) (1099511627776) := by simp only [q11EdgeS005G020082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G020082PE.getD 0 dflt).g.lo = q11EdgeS005G020082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G020082PE.getD 0 dflt).g.lo = N3.frac (-303500431) (34359738368) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G020082PE.getD 0 dflt).g.hi = q11EdgeS005G020082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G020082PE.getD 0 dflt).g.hi = N3.frac (-9712013789) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G020082PE.getD 0 dflt).l.lo = q11EdgeS005G020082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G020082PE.getD 0 dflt).l.lo = N3.frac (-15012391737) (274877906944) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G020082PE.getD 0 dflt).l.hi = q11EdgeS005G020082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G020082PE.getD 0 dflt).l.hi = N3.frac (-60049566947) (1099511627776) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G020082PE.getD 0 dflt).a.lo = q11EdgeS005G020082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G020082PE.getD 0 dflt).a.lo = N3.frac (165571431195) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G020082PE.getD 0 dflt).a.hi = q11EdgeS005G020082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G020082PE.getD 0 dflt).a.hi = N3.frac (165571431197) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-4927575901786200000 : Int) * 1 < (0 : Int) * 4714848236437740649 := by decide +kernel
  have hBridge38 : q11EdgeS005G020082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-4927575901786200000 : Int) * (-60049566947 : Int) * (81000475924413486510339260416 : Int) = (4623418734386473652823928125 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) = N3.frac (4623418734386473652823928125) (81000475924413486510339260416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-4927575901786200000 : Int) * (-15012391737 : Int) * (20250118981103371627584815104 : Int) = (1155854683615866756572334375 : Int) * 4714848236437740649 * 274877906944 := by decide +kernel
  have hBridge48 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) = N3.frac (1155854683615866756572334375) (20250118981103371627584815104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (942969647287548129800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-621700246144242608621 : Int) * 1 < (0 : Int) * 942969647287548129800 := by decide +kernel
  have hBridge52 : q11EdgeS005G020082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-621700246144242608621 : Int) * (165571431197 : Int) * (1036806091832492627332342533324800 : Int) = (-102935799529629429610967700549337 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi) = N3.frac (-102935799529629429610967700549337) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-621700246144242608621 : Int) * (165571431195 : Int) * (207361218366498525466468506664960 : Int) = (-20587159905677205823735843066419 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo) = N3.frac (-20587159905677205823735843066419) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((4623418734386473652823928125 : Int) * 1036806091832492627332342533324800 + (-102935799529629429610967700549337 : Int) * 81000475924413486510339260416) * (1036806091832492627332342533324800 : Int) = (-43756039729482566854821420549337 : Int) * 81000475924413486510339260416 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) = N3.frac (-43756039729482566854821420549337) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((1155854683615866756572334375 : Int) * 207361218366498525466468506664960 + (-20587159905677205823735843066419 : Int) * 20250118981103371627584815104) * (207361218366498525466468506664960 : Int) = (-8751207945450730236435139066419 : Int) * 20250118981103371627584815104 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) = N3.frac (-8751207945450730236435139066419) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G020082P01.g.lo = N3.frac (-1235762919) (1099511627776) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G020082P01.g.hi = N3.frac (-308940729) (274877906944) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G020082P01.l.lo = N3.frac (-144762303775) (2199023255552) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G020082P01.l.hi = N3.frac (-144762303773) (2199023255552) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G020082P01.a.lo = N3.frac (2502101857) (137438953472) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G020082P01.a.hi = N3.frac (10008407429) (549755813888) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G020082PE.getD 1 dflt).g.lo = q11EdgeS005G020082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G020082PE.getD 1 dflt).g.lo = N3.frac (-1235762919) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G020082PE.getD 1 dflt).g.hi = q11EdgeS005G020082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G020082PE.getD 1 dflt).g.hi = N3.frac (-308940729) (274877906944) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G020082PE.getD 1 dflt).l.lo = q11EdgeS005G020082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G020082PE.getD 1 dflt).l.lo = N3.frac (-144762303775) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G020082PE.getD 1 dflt).l.hi = q11EdgeS005G020082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G020082PE.getD 1 dflt).l.hi = N3.frac (-144762303773) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G020082PE.getD 1 dflt).a.lo = q11EdgeS005G020082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G020082PE.getD 1 dflt).a.lo = N3.frac (2502101857) (137438953472) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G020082PE.getD 1 dflt).a.hi = q11EdgeS005G020082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G020082PE.getD 1 dflt).a.hi = N3.frac (10008407429) (549755813888) := hBridge89.trans hBridge78
  have hInt91 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-4927575901786200000 : Int) * (-144762303773 : Int) * (162000951848826973020678520832 : Int) = (11145738118107629651552071875 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) = N3.frac (11145738118107629651552071875) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-4927575901786200000 : Int) * (-144762303775 : Int) * (162000951848826973020678520832 : Int) = (11145738118261616398482890625 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) = N3.frac (11145738118261616398482890625) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-621700246144242608621 : Int) * (10008407429 : Int) * (518403045916246313666171266662400 : Int) = (-6222229362121166329700755845409 : Int) * 942969647287548129800 * 549755813888 := by decide +kernel
  have hBridge105 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi) = N3.frac (-6222229362121166329700755845409) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (129600761479061578416542816665600 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-621700246144242608621 : Int) * (2502101857 : Int) * (129600761479061578416542816665600 : Int) = (-1555557340374866520889128309197 : Int) * 942969647287548129800 * 137438953472 := by decide +kernel
  have hBridge110 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo) = N3.frac (-1555557340374866520889128309197) (129600761479061578416542816665600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((11145738118107629651552071875 : Int) * 518403045916246313666171266662400 + (-6222229362121166329700755845409 : Int) * 162000951848826973020678520832) * (518403045916246313666171266662400 : Int) = (29444132615823248555265874154591 : Int) * 162000951848826973020678520832 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) = N3.frac (29444132615823248555265874154591) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (129600761479061578416542816665600 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (129600761479061578416542816665600 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((11145738118261616398482890625 : Int) * 129600761479061578416542816665600 + (-1555557340374866520889128309197 : Int) * 162000951848826973020678520832) * (129600761479061578416542816665600 : Int) = (7361033154234426597897184190803 : Int) * 162000951848826973020678520832 * 129600761479061578416542816665600 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) = N3.frac (7361033154234426597897184190803) (129600761479061578416542816665600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G020082P02.g.lo = N3.frac (473223355) (68719476736) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G020082P02.g.hi = N3.frac (7571573683) (1099511627776) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G020082P02.l.lo = N3.frac (-4081277433) (68719476736) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G020082P02.l.hi = N3.frac (-65300438927) (1099511627776) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G020082P02.a.lo = N3.frac (-126238709255) (1099511627776) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G020082P02.a.hi = N3.frac (-126238709253) (1099511627776) := by simp only [q11EdgeS005G020082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G020082PE.getD 2 dflt).g.lo = q11EdgeS005G020082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G020082PE.getD 2 dflt).g.lo = N3.frac (473223355) (68719476736) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G020082PE.getD 2 dflt).g.hi = q11EdgeS005G020082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G020082PE.getD 2 dflt).g.hi = N3.frac (7571573683) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G020082PE.getD 2 dflt).l.lo = q11EdgeS005G020082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G020082PE.getD 2 dflt).l.lo = N3.frac (-4081277433) (68719476736) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G020082PE.getD 2 dflt).l.hi = q11EdgeS005G020082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G020082PE.getD 2 dflt).l.hi = N3.frac (-65300438927) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G020082PE.getD 2 dflt).a.lo = q11EdgeS005G020082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G020082PE.getD 2 dflt).a.lo = N3.frac (-126238709255) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G020082PE.getD 2 dflt).a.hi = q11EdgeS005G020082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G020082PE.getD 2 dflt).a.hi = N3.frac (-126238709253) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-4927575901786200000 : Int) * (-65300438927 : Int) * (81000475924413486510339260416 : Int) = (5027701081761667239240740625 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) = N3.frac (5027701081761667239240740625) (81000475924413486510339260416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (5062529745275842906896203776 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-4927575901786200000 : Int) * (-4081277433 : Int) * (5062529745275842906896203776 : Int) = (314231317614916288294134375 : Int) * 4714848236437740649 * 68719476736 := by decide +kernel
  have hBridge148 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) = N3.frac (314231317614916288294134375) (5062529745275842906896203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-621700246144242608621 : Int) * (-126238709253 : Int) * (1036806091832492627332342533324800 : Int) = (78482636615521576969600690270113 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi) = N3.frac (78482636615521576969600690270113) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-621700246144242608621 : Int) * (-126238709255 : Int) * (207361218366498525466468506664960 : Int) = (15696527323352995492377835097471 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo) = N3.frac (15696527323352995492377835097471) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((5027701081761667239240740625 : Int) * 1036806091832492627332342533324800 + (78482636615521576969600690270113 : Int) * 81000475924413486510339260416) * (1036806091832492627332342533324800 : Int) = (142837210462070917631882170270113 : Int) * 81000475924413486510339260416 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) = N3.frac (142837210462070917631882170270113) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (5062529745275842906896203776 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((314231317614916288294134375 : Int) * 207361218366498525466468506664960 + (15696527323352995492377835097471 : Int) * 5062529745275842906896203776) * (207361218366498525466468506664960 : Int) = (28567442092859966660905579097471 : Int) * 5062529745275842906896203776 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) = N3.frac (28567442092859966660905579097471) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G020082P03.g.lo = N3.frac (1788522851) (137438953472) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G020082P03.g.hi = N3.frac (14308182811) (1099511627776) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G020082P03.l.lo = N3.frac (-39531948551) (1099511627776) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G020082P03.l.hi = N3.frac (-19765974275) (549755813888) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G020082P03.a.lo = N3.frac (-268164863067) (1099511627776) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G020082P03.a.hi = N3.frac (-268164863065) (1099511627776) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G020082PE.getD 3 dflt).g.lo = q11EdgeS005G020082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G020082PE.getD 3 dflt).g.lo = N3.frac (1788522851) (137438953472) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G020082PE.getD 3 dflt).g.hi = q11EdgeS005G020082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G020082PE.getD 3 dflt).g.hi = N3.frac (14308182811) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G020082PE.getD 3 dflt).l.lo = q11EdgeS005G020082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G020082PE.getD 3 dflt).l.lo = N3.frac (-39531948551) (1099511627776) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G020082PE.getD 3 dflt).l.hi = q11EdgeS005G020082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G020082PE.getD 3 dflt).l.hi = N3.frac (-19765974275) (549755813888) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G020082PE.getD 3 dflt).a.lo = q11EdgeS005G020082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G020082PE.getD 3 dflt).a.lo = N3.frac (-268164863067) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G020082PE.getD 3 dflt).a.hi = q11EdgeS005G020082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G020082PE.getD 3 dflt).a.hi = N3.frac (-268164863065) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-4927575901786200000 : Int) * (-19765974275 : Int) * (40500237962206743255169630208 : Int) = (1521849039262749308593828125 : Int) * 4714848236437740649 * 549755813888 := by decide +kernel
  have hBridge191 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) = N3.frac (1521849039262749308593828125) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-4927575901786200000 : Int) * (-39531948551 : Int) * (81000475924413486510339260416 : Int) = (3043698078602491990653065625 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge196 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) = N3.frac (3043698078602491990653065625) (81000475924413486510339260416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-621700246144242608621 : Int) * (-268164863065 : Int) * (207361218366498525466468506664960 : Int) = (33343632274949522675797770696673 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi) = N3.frac (33343632274949522675797770696673) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-621700246144242608621 : Int) * (-268164863067 : Int) * (1036806091832492627332342533324800 : Int) = (166718161375991013871277338700607 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo) = N3.frac (166718161375991013871277338700607) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((1521849039262749308593828125 : Int) * 207361218366498525466468506664960 + (33343632274949522675797770696673 : Int) * 40500237962206743255169630208) * (207361218366498525466468506664960 : Int) = (41135499355974799135798170696673 : Int) * 40500237962206743255169630208 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) = N3.frac (41135499355974799135798170696673) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((3043698078602491990653065625 : Int) * 1036806091832492627332342533324800 + (166718161375991013871277338700607 : Int) * 81000475924413486510339260416) * (1036806091832492627332342533324800 : Int) = (205677496782102911351636578700607 : Int) * 81000475924413486510339260416 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) = N3.frac (205677496782102911351636578700607) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G020082P04.g.lo = N3.frac (1048577667) (68719476736) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G020082P04.g.hi = N3.frac (4194310669) (274877906944) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G020082P04.l.lo = N3.frac (614382785) (274877906944) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G020082P04.l.hi = N3.frac (2457531141) (1099511627776) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G020082P04.a.lo = N3.frac (-200782784157) (549755813888) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G020082P04.a.hi = N3.frac (-401565568311) (1099511627776) := by simp only [q11EdgeS005G020082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G020082PE.getD 4 dflt).g.lo = q11EdgeS005G020082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G020082PE.getD 4 dflt).g.lo = N3.frac (1048577667) (68719476736) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G020082PE.getD 4 dflt).g.hi = q11EdgeS005G020082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G020082PE.getD 4 dflt).g.hi = N3.frac (4194310669) (274877906944) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G020082PE.getD 4 dflt).l.lo = q11EdgeS005G020082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G020082PE.getD 4 dflt).l.lo = N3.frac (614382785) (274877906944) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G020082PE.getD 4 dflt).l.hi = q11EdgeS005G020082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G020082PE.getD 4 dflt).l.hi = N3.frac (2457531141) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G020082PE.getD 4 dflt).a.lo = q11EdgeS005G020082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G020082PE.getD 4 dflt).a.lo = N3.frac (-200782784157) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G020082PE.getD 4 dflt).a.hi = q11EdgeS005G020082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G020082PE.getD 4 dflt).a.hi = N3.frac (-401565568311) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-4927575901786200000 : Int) * (2457531141 : Int) * (81000475924413486510339260416 : Int) = (-189213612941886625375846875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) = N3.frac (-189213612941886625375846875) (81000475924413486510339260416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-4927575901786200000 : Int) * (614382785 : Int) * (20250118981103371627584815104 : Int) = (-47303403216223312977609375 : Int) * 4714848236437740649 * 274877906944 := by decide +kernel
  have hBridge244 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) = N3.frac (-47303403216223312977609375) (20250118981103371627584815104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-621700246144242608621 : Int) * (-401565568311 : Int) * (1036806091832492627332342533324800 : Int) = (249653412662001369611553013009131 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi) = N3.frac (249653412662001369611553013009131) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-621700246144242608621 : Int) * (-200782784157 : Int) * (518403045916246313666171266662400 : Int) = (124826706331933235174992870417497 : Int) * 942969647287548129800 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo) = N3.frac (124826706331933235174992870417497) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-189213612941886625375846875 : Int) * 1036806091832492627332342533324800 + (249653412662001369611553013009131 : Int) * 81000475924413486510339260416) * (1036806091832492627332342533324800 : Int) = (247231478416345220806742173009131 : Int) * 81000475924413486510339260416 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) = N3.frac (247231478416345220806742173009131) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-47303403216223312977609375 : Int) * 518403045916246313666171266662400 + (124826706331933235174992870417497 : Int) * 20250118981103371627584815104) * (518403045916246313666171266662400 : Int) = (123615739209597918362766070417497 : Int) * 20250118981103371627584815104 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) = N3.frac (123615739209597918362766070417497) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G020082P05.g.lo = N3.frac (13163352287) (1099511627776) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G020082P05.g.hi = N3.frac (6581676145) (549755813888) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G020082P05.l.lo = N3.frac (114342944111) (2199023255552) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G020082P05.l.hi = N3.frac (114342944113) (2199023255552) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G020082P05.a.lo = N3.frac (-261843045335) (549755813888) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G020082P05.a.hi = N3.frac (-130921522667) (274877906944) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G020082PE.getD 5 dflt).g.lo = q11EdgeS005G020082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G020082PE.getD 5 dflt).g.lo = N3.frac (13163352287) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G020082PE.getD 5 dflt).g.hi = q11EdgeS005G020082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G020082PE.getD 5 dflt).g.hi = N3.frac (6581676145) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G020082PE.getD 5 dflt).l.lo = q11EdgeS005G020082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G020082PE.getD 5 dflt).l.lo = N3.frac (114342944111) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G020082PE.getD 5 dflt).l.hi = q11EdgeS005G020082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G020082PE.getD 5 dflt).l.hi = N3.frac (114342944113) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G020082PE.getD 5 dflt).a.lo = q11EdgeS005G020082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G020082PE.getD 5 dflt).a.lo = N3.frac (-261843045335) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G020082PE.getD 5 dflt).a.hi = q11EdgeS005G020082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G020082PE.getD 5 dflt).a.hi = N3.frac (-130921522667) (274877906944) := hBridge281.trans hBridge270
  have hInt283 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-4927575901786200000 : Int) * (114342944113 : Int) * (162000951848826973020678520832 : Int) = (-8803648999226641304291259375 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) = N3.frac (-8803648999226641304291259375) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-4927575901786200000 : Int) * (114342944111 : Int) * (162000951848826973020678520832 : Int) = (-8803648999072654557360440625 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) = N3.frac (-8803648999072654557360440625) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-621700246144242608621 : Int) * (-130921522667 : Int) * (259201522958123156833085633331200 : Int) = (81393942867652938036121461112207 : Int) * 942969647287548129800 * 274877906944 := by decide +kernel
  have hBridge297 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi) = N3.frac (81393942867652938036121461112207) (259201522958123156833085633331200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-621700246144242608621 : Int) * (-261843045335 : Int) * (103680609183249262733234253332480 : Int) = (32557577147185515263677432966607 : Int) * 942969647287548129800 * 549755813888 := by decide +kernel
  have hBridge302 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo) = N3.frac (32557577147185515263677432966607) (103680609183249262733234253332480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-8803648999226641304291259375 : Int) * 259201522958123156833085633331200 + (81393942867652938036121461112207 : Int) * 162000951848826973020678520832) * (259201522958123156833085633331200 : Int) = (67308104468890311949255446112207 : Int) * 162000951848826973020678520832 * 259201522958123156833085633331200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) = N3.frac (67308104468890311949255446112207) (259201522958123156833085633331200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-8803648999072654557360440625 : Int) * 103680609183249262733234253332480 + (32557577147185515263677432966607 : Int) * 162000951848826973020678520832) * (103680609183249262733234253332480 : Int) = (26923241787779016346966750966607 : Int) * 162000951848826973020678520832 * 103680609183249262733234253332480 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) = N3.frac (26923241787779016346966750966607) (103680609183249262733234253332480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G020082P06.g.lo = N3.frac (527398433) (274877906944) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G020082P06.g.hi = N3.frac (2109593735) (1099511627776) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G020082P06.l.lo = N3.frac (120893909365) (1099511627776) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G020082P06.l.hi = N3.frac (241787818733) (2199023255552) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G020082P06.a.lo = N3.frac (-633291978001) (1099511627776) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G020082P06.a.hi = N3.frac (-633291977999) (1099511627776) := by simp only [q11EdgeS005G020082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G020082PE.getD 6 dflt).g.lo = q11EdgeS005G020082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G020082PE.getD 6 dflt).g.lo = N3.frac (527398433) (274877906944) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G020082PE.getD 6 dflt).g.hi = q11EdgeS005G020082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G020082PE.getD 6 dflt).g.hi = N3.frac (2109593735) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G020082PE.getD 6 dflt).l.lo = q11EdgeS005G020082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G020082PE.getD 6 dflt).l.lo = N3.frac (120893909365) (1099511627776) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G020082PE.getD 6 dflt).l.hi = q11EdgeS005G020082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G020082PE.getD 6 dflt).l.hi = N3.frac (241787818733) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G020082PE.getD 6 dflt).a.lo = q11EdgeS005G020082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G020082PE.getD 6 dflt).a.lo = N3.frac (-633291978001) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G020082PE.getD 6 dflt).a.hi = q11EdgeS005G020082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G020082PE.getD 6 dflt).a.hi = N3.frac (-633291977999) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-4927575901786200000 : Int) * (241787818733 : Int) * (162000951848826973020678520832 : Int) = (-18616059827096574008138821875 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) = N3.frac (-18616059827096574008138821875) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-4927575901786200000 : Int) * (120893909365 : Int) * (81000475924413486510339260416 : Int) = (-9308029913432796943871296875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge340 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) = N3.frac (-9308029913432796943871296875) (81000475924413486510339260416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-621700246144242608621 : Int) * (-633291977999 : Int) * (1036806091832492627332342533324800 : Int) = (393717778603152574679328699729379 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi) = N3.frac (393717778603152574679328699729379) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-621700246144242608621 : Int) * (-633291978001 : Int) * (1036806091832492627332342533324800 : Int) = (393717778604395975171617184946621 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo) = N3.frac (393717778604395975171617184946621) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-18616059827096574008138821875 : Int) * 1036806091832492627332342533324800 + (393717778603152574679328699729379 : Int) * 162000951848826973020678520832) * (1036806091832492627332342533324800 : Int) = (274574995709734501027240239729379 : Int) * 162000951848826973020678520832 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) = N3.frac (274574995709734501027240239729379) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-9308029913432796943871296875 : Int) * 1036806091832492627332342533324800 + (393717778604395975171617184946621 : Int) * 81000475924413486510339260416) * (1036806091832492627332342533324800 : Int) = (274574995712456174290064584946621 : Int) * 81000475924413486510339260416 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) = N3.frac (274574995712456174290064584946621) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G020082P07.g.lo = N3.frac (-17295219753) (1099511627776) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G020082P07.g.hi = N3.frac (-2161902445) (137438953472) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G020082P07.l.lo = N3.frac (190281366905) (1099511627776) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G020082P07.l.hi = N3.frac (380562734327) (2199023255552) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G020082P07.a.lo = N3.frac (-356623893) (536870912) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G020082P07.a.hi = N3.frac (-365182866431) (549755813888) := by simp only [q11EdgeS005G020082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G020082PE.getD 7 dflt).g.lo = q11EdgeS005G020082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G020082PE.getD 7 dflt).g.lo = N3.frac (-17295219753) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G020082PE.getD 7 dflt).g.hi = q11EdgeS005G020082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G020082PE.getD 7 dflt).g.hi = N3.frac (-2161902445) (137438953472) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G020082PE.getD 7 dflt).l.lo = q11EdgeS005G020082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G020082PE.getD 7 dflt).l.lo = N3.frac (190281366905) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G020082PE.getD 7 dflt).l.hi = q11EdgeS005G020082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G020082PE.getD 7 dflt).l.hi = N3.frac (380562734327) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G020082PE.getD 7 dflt).a.lo = q11EdgeS005G020082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G020082PE.getD 7 dflt).a.lo = N3.frac (-356623893) (536870912) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G020082PE.getD 7 dflt).a.hi = q11EdgeS005G020082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G020082PE.getD 7 dflt).a.hi = N3.frac (-365182866431) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-4927575901786200000 : Int) * (380562734327 : Int) * (162000951848826973020678520832 : Int) = (-29300808731056079302420115625 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) = N3.frac (-29300808731056079302420115625) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-4927575901786200000 : Int) * (190281366905 : Int) * (81000475924413486510339260416 : Int) = (-14650404345625252610401734375 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) = N3.frac (-14650404345625252610401734375) (81000475924413486510339260416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-621700246144242608621 : Int) * (-365182866431 : Int) * (518403045916246313666171266662400 : Int) = (227034277947812771303701652101651 : Int) * 942969647287548129800 * 549755813888 := by decide +kernel
  have hBridge393 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi) = N3.frac (227034277947812771303701652101651) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (506252974527584290689620377600 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-621700246144242608621 : Int) * (-356623893 : Int) * (506252974527584290689620377600 : Int) = (221713162059018038622896381553 : Int) * 942969647287548129800 * 536870912 := by decide +kernel
  have hBridge398 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo) = N3.frac (221713162059018038622896381553) (506252974527584290689620377600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-29300808731056079302420115625 : Int) * 518403045916246313666171266662400 + (227034277947812771303701652101651 : Int) * 162000951848826973020678520832) * (518403045916246313666171266662400 : Int) = (133271690008433317535957282101651 : Int) * 162000951848826973020678520832 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)) = N3.frac (133271690008433317535957282101651) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (506252974527584290689620377600 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (2025011898110337162758481510400 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-14650404345625252610401734375 : Int) * 506252974527584290689620377600 + (221713162059018038622896381553 : Int) * 81000475924413486510339260416) * (2025011898110337162758481510400 : Int) = (520592539595440839231542166837 : Int) * 81000475924413486510339260416 * 506252974527584290689620377600 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)) = N3.frac (520592539595440839231542166837) (2025011898110337162758481510400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G020082P08.g.lo = N3.frac (-11395928879) (274877906944) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G020082P08.g.hi = N3.frac (-5697964439) (137438953472) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G020082P08.l.lo = N3.frac (525287260339) (2199023255552) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G020082P08.l.hi = N3.frac (525287260343) (2199023255552) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G020082P08.a.lo = N3.frac (-815672554997) (1099511627776) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G020082P08.a.hi = N3.frac (-815672554995) (1099511627776) := by simp only [q11EdgeS005G020082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G020082PE.getD 8 dflt).g.lo = q11EdgeS005G020082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G020082PE.getD 8 dflt).g.lo = N3.frac (-11395928879) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G020082PE.getD 8 dflt).g.hi = q11EdgeS005G020082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G020082PE.getD 8 dflt).g.hi = N3.frac (-5697964439) (137438953472) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G020082PE.getD 8 dflt).l.lo = q11EdgeS005G020082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G020082PE.getD 8 dflt).l.lo = N3.frac (525287260339) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G020082PE.getD 8 dflt).l.hi = q11EdgeS005G020082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G020082PE.getD 8 dflt).l.hi = N3.frac (525287260343) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G020082PE.getD 8 dflt).a.lo = q11EdgeS005G020082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G020082PE.getD 8 dflt).a.lo = N3.frac (-815672554997) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G020082PE.getD 8 dflt).a.hi = q11EdgeS005G020082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G020082PE.getD 8 dflt).a.hi = N3.frac (-815672554995) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-4927575901786200000 : Int) * (525287260343 : Int) * (162000951848826973020678520832 : Int) = (-40443638212210322470697915625 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) = N3.frac (-40443638212210322470697915625) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-4927575901786200000 : Int) * (525287260339 : Int) * (162000951848826973020678520832 : Int) = (-40443638211902348976836278125 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) = N3.frac (-40443638211902348976836278125) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-621700246144242608621 : Int) * (-815672554995 : Int) * (207361218366498525466468506664960 : Int) = (101420765642698953176606976722379 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi) = N3.frac (101420765642698953176606976722379) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-621700246144242608621 : Int) * (-815672554997 : Int) * (1036806091832492627332342533324800 : Int) = (507103828214738166375323368829137 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo) = N3.frac (507103828214738166375323368829137) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-40443638212210322470697915625 : Int) * 207361218366498525466468506664960 + (101420765642698953176606976722379 : Int) * 162000951848826973020678520832) * (207361218366498525466468506664960 : Int) = (49652908731069740414113644722379 : Int) * 162000951848826973020678520832 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi)) = N3.frac (49652908731069740414113644722379) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-40443638211902348976836278125 : Int) * 1036806091832492627332342533324800 + (507103828214738166375323368829137 : Int) * 162000951848826973020678520832) * (1036806091832492627332342533324800 : Int) = (248264543658563132923571188829137 : Int) * 162000951848826973020678520832 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo)) = N3.frac (248264543658563132923571188829137) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G020082F00.g.lo = N3.frac (27438589555) (549755813888) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G020082F00.g.hi = N3.frac (54877179113) (1099511627776) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G020082F00.l.lo = N3.frac (565231505381) (2199023255552) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G020082F00.l.hi = N3.frac (565231505383) (2199023255552) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G020082F00.a.lo = N3.frac (837042612783) (1099511627776) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G020082F00.a.hi = N3.frac (837042612785) (1099511627776) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G020082FE.getD 0 dflt).g.lo = q11EdgeS005G020082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G020082FE.getD 0 dflt).g.lo = N3.frac (27438589555) (549755813888) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G020082FE.getD 0 dflt).g.hi = q11EdgeS005G020082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G020082FE.getD 0 dflt).g.hi = N3.frac (54877179113) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G020082FE.getD 0 dflt).l.lo = q11EdgeS005G020082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G020082FE.getD 0 dflt).l.lo = N3.frac (565231505381) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G020082FE.getD 0 dflt).l.hi = q11EdgeS005G020082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G020082FE.getD 0 dflt).l.hi = N3.frac (565231505383) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G020082FE.getD 0 dflt).a.lo = q11EdgeS005G020082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G020082FE.getD 0 dflt).a.lo = N3.frac (837042612783) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G020082FE.getD 0 dflt).a.hi = q11EdgeS005G020082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G020082FE.getD 0 dflt).a.hi = N3.frac (837042612785) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-4927575901786200000 : Int) * (565231505383 : Int) * (162000951848826973020678520832 : Int) = (-43519080388368868509611165625 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) = N3.frac (-43519080388368868509611165625) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-4927575901786200000 : Int) * (565231505381 : Int) * (162000951848826973020678520832 : Int) = (-43519080388214881762680346875 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) = N3.frac (-43519080388214881762680346875) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-621700246144242608621 : Int) * (837042612785 : Int) * (207361218366498525466468506664960 : Int) = (-104077919680330891021009201163897 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi) = N3.frac (-104077919680330891021009201163897) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-621700246144242608621 : Int) * (837042612783 : Int) * (1036806091832492627332342533324800 : Int) = (-520389598400411054612757520602243 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo) = N3.frac (-520389598400411054612757520602243) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-43519080388368868509611165625 : Int) * 207361218366498525466468506664960 + (-104077919680330891021009201163897 : Int) * 162000951848826973020678520832) * (207361218366498525466468506664960 : Int) = (-159782342577443042713311493163897 : Int) * 162000951848826973020678520832 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)) = N3.frac (-159782342577443042713311493163897) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-43519080388214881762680346875 : Int) * 1036806091832492627332342533324800 + (-520389598400411054612757520602243 : Int) * 162000951848826973020678520832) * (1036806091832492627332342533324800 : Int) = (-798911712884986297893911740602243 : Int) * 162000951848826973020678520832 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)) = N3.frac (-798911712884986297893911740602243) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G020082F01.g.lo = N3.frac (617871671639) (1099511627776) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G020082F01.g.hi = N3.frac (154467917911) (274877906944) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G020082F01.l.lo = N3.frac (1642991310575) (2199023255552) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G020082F01.l.hi = N3.frac (1642991310577) (2199023255552) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G020082F01.a.lo = N3.frac (1221929217211) (1099511627776) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G020082F01.a.hi = N3.frac (1221929217213) (1099511627776) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G020082FE.getD 1 dflt).g.lo = q11EdgeS005G020082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G020082FE.getD 1 dflt).g.lo = N3.frac (617871671639) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G020082FE.getD 1 dflt).g.hi = q11EdgeS005G020082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G020082FE.getD 1 dflt).g.hi = N3.frac (154467917911) (274877906944) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G020082FE.getD 1 dflt).l.lo = q11EdgeS005G020082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G020082FE.getD 1 dflt).l.lo = N3.frac (1642991310575) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G020082FE.getD 1 dflt).l.hi = q11EdgeS005G020082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G020082FE.getD 1 dflt).l.hi = N3.frac (1642991310577) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G020082FE.getD 1 dflt).a.lo = q11EdgeS005G020082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G020082FE.getD 1 dflt).a.lo = N3.frac (1221929217211) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G020082FE.getD 1 dflt).a.hi = q11EdgeS005G020082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G020082FE.getD 1 dflt).a.hi = N3.frac (1221929217213) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-4927575901786200000 : Int) * (1642991310577 : Int) * (162000951848826973020678520832 : Int) = (-126499443575677365207072459375 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) = N3.frac (-126499443575677365207072459375) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-4927575901786200000 : Int) * (1642991310575 : Int) * (162000951848826973020678520832 : Int) = (-126499443575523378460141640625 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) = N3.frac (-126499443575523378460141640625) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-621700246144242608621 : Int) * (1221929217213 : Int) * (1036806091832492627332342533324800 : Int) = (-759673695112163792239019655393273 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi) = N3.frac (-759673695112163792239019655393273) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-621700246144242608621 : Int) * (1221929217211 : Int) * (1036806091832492627332342533324800 : Int) = (-759673695110920391746731170176031 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo) = N3.frac (-759673695110920391746731170176031) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-126499443575677365207072459375 : Int) * 1036806091832492627332342533324800 + (-759673695112163792239019655393273 : Int) * 162000951848826973020678520832) * (1036806091832492627332342533324800 : Int) = (-1569270133996498929564283395393273 : Int) * 162000951848826973020678520832 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) = N3.frac (-1569270133996498929564283395393273) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-126499443575523378460141640625 : Int) * 1036806091832492627332342533324800 + (-759673695110920391746731170176031 : Int) * 162000951848826973020678520832) * (1036806091832492627332342533324800 : Int) = (-1569270133994270013891637670176031 : Int) * 162000951848826973020678520832 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) = N3.frac (-1569270133994270013891637670176031) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G020082F02.g.lo = N3.frac (1650047080021) (1099511627776) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G020082F02.g.hi = N3.frac (825023540013) (549755813888) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G020082F02.l.lo = N3.frac (2444842138251) (2199023255552) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G020082F02.l.hi = N3.frac (2444842138253) (2199023255552) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G020082F02.a.lo = N3.frac (691453720807) (549755813888) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G020082F02.a.hi = N3.frac (86431715101) (68719476736) := by simp only [q11EdgeS005G020082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G020082FE.getD 2 dflt).g.lo = q11EdgeS005G020082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G020082FE.getD 2 dflt).g.lo = N3.frac (1650047080021) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G020082FE.getD 2 dflt).g.hi = q11EdgeS005G020082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G020082FE.getD 2 dflt).g.hi = N3.frac (825023540013) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G020082FE.getD 2 dflt).l.lo = q11EdgeS005G020082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G020082FE.getD 2 dflt).l.lo = N3.frac (2444842138251) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G020082FE.getD 2 dflt).l.hi = q11EdgeS005G020082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G020082FE.getD 2 dflt).l.hi = N3.frac (2444842138253) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G020082FE.getD 2 dflt).a.lo = q11EdgeS005G020082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G020082FE.getD 2 dflt).a.lo = N3.frac (691453720807) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G020082FE.getD 2 dflt).a.hi = q11EdgeS005G020082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G020082FE.getD 2 dflt).a.hi = N3.frac (86431715101) (68719476736) := hBridge569.trans hBridge558
  have hInt571 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-4927575901786200000 : Int) * (2444842138253 : Int) * (162000951848826973020678520832 : Int) = (-188236643814483248906992321875 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) = N3.frac (-188236643814483248906992321875) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-4927575901786200000 : Int) * (2444842138251 : Int) * (162000951848826973020678520832 : Int) = (-188236643814329262160061503125 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) = N3.frac (-188236643814329262160061503125) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (64800380739530789208271408332800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-621700246144242608621 : Int) * (86431715101 : Int) * (64800380739530789208271408332800 : Int) = (-53734618552960750899755318485721 : Int) * 942969647287548129800 * 68719476736 := by decide +kernel
  have hBridge585 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi) = N3.frac (-53734618552960750899755318485721) (64800380739530789208271408332800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-621700246144242608621 : Int) * (691453720807 : Int) * (518403045916246313666171266662400 : Int) = (-429876948423064306951898305277147 : Int) * 942969647287548129800 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo) = N3.frac (-429876948423064306951898305277147) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (64800380739530789208271408332800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (64800380739530789208271408332800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-188236643814483248906992321875 : Int) * 64800380739530789208271408332800 + (-53734618552960750899755318485721 : Int) * 162000951848826973020678520832) * (64800380739530789208271408332800 : Int) = (-129029276078754050462552247235721 : Int) * 162000951848826973020678520832 * 64800380739530789208271408332800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)) = N3.frac (-129029276078754050462552247235721) (64800380739530789208271408332800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-188236643814329262160061503125 : Int) * 518403045916246313666171266662400 + (-429876948423064306951898305277147 : Int) * 162000951848826973020678520832) * (518403045916246313666171266662400 : Int) = (-1032234208628917945864095115277147 : Int) * 162000951848826973020678520832 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)) = N3.frac (-1032234208628917945864095115277147) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G020082F03.g.lo = N3.frac (1515096936887) (549755813888) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G020082F03.g.hi = N3.frac (757548468445) (274877906944) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G020082F03.l.lo = N3.frac (762541525833) (549755813888) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G020082F03.l.hi = N3.frac (1525083051667) (1099511627776) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G020082F03.a.lo = N3.frac (1467578471445) (1099511627776) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G020082F03.a.hi = N3.frac (1467578471447) (1099511627776) := by simp only [q11EdgeS005G020082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G020082FE.getD 3 dflt).g.lo = q11EdgeS005G020082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G020082FE.getD 3 dflt).g.lo = N3.frac (1515096936887) (549755813888) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G020082FE.getD 3 dflt).g.hi = q11EdgeS005G020082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G020082FE.getD 3 dflt).g.hi = N3.frac (757548468445) (274877906944) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G020082FE.getD 3 dflt).l.lo = q11EdgeS005G020082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G020082FE.getD 3 dflt).l.lo = N3.frac (762541525833) (549755813888) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G020082FE.getD 3 dflt).l.hi = q11EdgeS005G020082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G020082FE.getD 3 dflt).l.hi = N3.frac (1525083051667) (1099511627776) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G020082FE.getD 3 dflt).a.lo = q11EdgeS005G020082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G020082FE.getD 3 dflt).a.lo = N3.frac (1467578471445) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G020082FE.getD 3 dflt).a.hi = q11EdgeS005G020082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G020082FE.getD 3 dflt).a.hi = N3.frac (1467578471447) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-4927575901786200000 : Int) * (1525083051667 : Int) * (81000475924413486510339260416 : Int) = (-117421288962763552690431178125 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge623 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) = N3.frac (-117421288962763552690431178125) (81000475924413486510339260416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-4927575901786200000 : Int) * (762541525833 : Int) * (40500237962206743255169630208 : Int) = (-58710644481343279658482884375 : Int) * 4714848236437740649 * 549755813888 := by decide +kernel
  have hBridge628 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) = N3.frac (-58710644481343279658482884375) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-621700246144242608621 : Int) * (1467578471447 : Int) * (1036806091832492627332342533324800 : Int) = (-912393896934591223039535044544587 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi) = N3.frac (-912393896934591223039535044544587) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-621700246144242608621 : Int) * (1467578471445 : Int) * (207361218366498525466468506664960 : Int) = (-182478779386669564509449311865469 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo) = N3.frac (-182478779386669564509449311865469) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-117421288962763552690431178125 : Int) * 1036806091832492627332342533324800 + (-912393896934591223039535044544587 : Int) * 81000475924413486510339260416) * (1036806091832492627332342533324800 : Int) = (-2415386395657964697477054124544587 : Int) * 81000475924413486510339260416 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)) = N3.frac (-2415386395657964697477054124544587) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-58710644481343279658482884375 : Int) * 207361218366498525466468506664960 + (-182478779386669564509449311865469 : Int) * 40500237962206743255169630208) * (207361218366498525466468506664960 : Int) = (-483077279131147156360881679865469 : Int) * 40500237962206743255169630208 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)) = N3.frac (-483077279131147156360881679865469) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G020082F04.g.lo = N3.frac (73118597577) (17179869184) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G020082F04.g.hi = N3.frac (146237195155) (34359738368) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G020082F04.l.lo = N3.frac (55167724005) (34359738368) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G020082F04.l.hi = N3.frac (882683584083) (549755813888) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G020082F04.a.lo = N3.frac (1519221026799) (1099511627776) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G020082F04.a.hi = N3.frac (1519221026801) (1099511627776) := by simp only [q11EdgeS005G020082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G020082FE.getD 4 dflt).g.lo = q11EdgeS005G020082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G020082FE.getD 4 dflt).g.lo = N3.frac (73118597577) (17179869184) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G020082FE.getD 4 dflt).g.hi = q11EdgeS005G020082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G020082FE.getD 4 dflt).g.hi = N3.frac (146237195155) (34359738368) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G020082FE.getD 4 dflt).l.lo = q11EdgeS005G020082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G020082FE.getD 4 dflt).l.lo = N3.frac (55167724005) (34359738368) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G020082FE.getD 4 dflt).l.hi = q11EdgeS005G020082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G020082FE.getD 4 dflt).l.hi = N3.frac (882683584083) (549755813888) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G020082FE.getD 4 dflt).a.lo = q11EdgeS005G020082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G020082FE.getD 4 dflt).a.lo = N3.frac (1519221026799) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G020082FE.getD 4 dflt).a.hi = q11EdgeS005G020082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G020082FE.getD 4 dflt).a.hi = N3.frac (1519221026801) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-4927575901786200000 : Int) * (882683584083 : Int) * (40500237962206743255169630208 : Int) = (-67960786841088497149828978125 : Int) * 4714848236437740649 * 549755813888 := by decide +kernel
  have hBridge671 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.hi) = N3.frac (-67960786841088497149828978125) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (2531264872637921453448101888 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-4927575901786200000 : Int) * (55167724005 : Int) * (2531264872637921453448101888 : Int) = (-4247549177553594814339546875 : Int) * 4714848236437740649 * 34359738368 := by decide +kernel
  have hBridge676 : (q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.lo) = N3.frac (-4247549177553594814339546875) (2531264872637921453448101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-621700246144242608621 : Int) * (1519221026801 : Int) * (1036806091832492627332342533324800 : Int) = (-944500086309690697023650394651421 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.hi) = N3.frac (-944500086309690697023650394651421) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-621700246144242608621 : Int) * (1519221026799 : Int) * (1036806091832492627332342533324800 : Int) = (-944500086308447296531361909434179 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.lo) = N3.frac (-944500086308447296531361909434179) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-67960786841088497149828978125 : Int) * 1036806091832492627332342533324800 + (-944500086309690697023650394651421 : Int) * 40500237962206743255169630208) * (1036806091832492627332342533324800 : Int) = (-2684296229441556224059272234651421 : Int) * 40500237962206743255169630208 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.hi)) = N3.frac (-2684296229441556224059272234651421) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (2531264872637921453448101888 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-4247549177553594814339546875 : Int) * 1036806091832492627332342533324800 + (-944500086308447296531361909434179 : Int) * 2531264872637921453448101888) * (1036806091832492627332342533324800 : Int) = (-2684296229434399732484840309434179 : Int) * 2531264872637921453448101888 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.lo)) = N3.frac (-2684296229434399732484840309434179) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G020082E0.g.lo = N3.frac (-16460538205) (1099511627776) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G020082E0.g.hi = N3.frac (-16460538201) (1099511627776) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G020082E0.l.lo = N3.frac (4068777181) (274877906944) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G020082E0.l.hi = N3.frac (16275108725) (1099511627776) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G020082E0.a.lo = N3.frac (218032885441) (549755813888) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G020082E0.a.hi = N3.frac (109016442721) (274877906944) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-4927575901786200000 : Int) * (16275108725 : Int) * (81000475924413486510339260416 : Int) = (-1253075524254067604759296875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge707 : (q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) = N3.frac (-1253075524254067604759296875) (81000475924413486510339260416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-4927575901786200000 : Int) * (4068777181 : Int) * (20250118981103371627584815104 : Int) = (-313268881044268557823471875 : Int) * 4714848236437740649 * 274877906944 := by decide +kernel
  have hBridge712 : (q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) = N3.frac (-313268881044268557823471875) (20250118981103371627584815104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-621700246144242608621 : Int) * (109016442721 : Int) * (259201522958123156833085633331200 : Int) = (-67775549273415425446658867297741 : Int) * 942969647287548129800 * 274877906944 := by decide +kernel
  have hBridge717 : (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi) = N3.frac (-67775549273415425446658867297741) (259201522958123156833085633331200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-621700246144242608621 : Int) * (218032885441 : Int) * (518403045916246313666171266662400 : Int) = (-135551098546209150647173491986861 : Int) * 942969647287548129800 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo) = N3.frac (-135551098546209150647173491986861) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (81000475924413486510339260416 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-1253075524254067604759296875 : Int) * 259201522958123156833085633331200 + (-67775549273415425446658867297741 : Int) * 81000475924413486510339260416) * (259201522958123156833085633331200 : Int) = (-71785390951028441781888617297741 : Int) * 81000475924413486510339260416 * 259201522958123156833085633331200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)) = N3.frac (-71785390951028441781888617297741) (259201522958123156833085633331200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-313268881044268557823471875 : Int) * 518403045916246313666171266662400 + (-135551098546209150647173491986861 : Int) * 20250118981103371627584815104) * (518403045916246313666171266662400 : Int) = (-143570781900942425727454371986861 : Int) * 20250118981103371627584815104 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)) = N3.frac (-143570781900942425727454371986861) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G020082E2.g.lo = N3.frac (-403914933909) (1099511627776) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G020082E2.g.hi = N3.frac (-25244683369) (68719476736) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G020082E2.l.lo = N3.frac (1365383095277) (2199023255552) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G020082E2.l.hi = N3.frac (1365383095279) (2199023255552) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G020082E2.a.lo = N3.frac (-1147423787217) (1099511627776) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G020082E2.a.hi = N3.frac (-1147423787215) (1099511627776) := by simp only [q11EdgeS005G020082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-4927575901786200000 : Int) * (1365383095279 : Int) * (162000951848826973020678520832 : Int) = (-105125450578172679076364840625 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.hi) = N3.frac (-105125450578172679076364840625) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-4927575901786200000 : Int) * (1365383095277 : Int) * (162000951848826973020678520832 : Int) = (-105125450578018692329434021875 : Int) * 4714848236437740649 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.lo) = N3.frac (-105125450578018692329434021875) (162000951848826973020678520832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-621700246144242608621 : Int) * (-1147423787215 : Int) * (207361218366498525466468506664960 : Int) = (142670730188664911030335765716103 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.hi) = N3.frac (142670730188664911030335765716103) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-621700246144242608621 : Int) * (-1147423787217 : Int) * (1036806091832492627332342533324800 : Int) = (713353650944567955643967313797757 : Int) * 942969647287548129800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.lo) = N3.frac (713353650944567955643967313797757) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-105125450578172679076364840625 : Int) * 207361218366498525466468506664960 + (142670730188664911030335765716103 : Int) * 162000951848826973020678520832) * (207361218366498525466468506664960 : Int) = (8110153448603881812588769716103 : Int) * 162000951848826973020678520832 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.hi)) = N3.frac (8110153448603881812588769716103) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (162000951848826973020678520832 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-105125450578018692329434021875 : Int) * 1036806091832492627332342533324800 + (713353650944567955643967313797757 : Int) * 162000951848826973020678520832) * (1036806091832492627332342533324800 : Int) = (40550767245248324735589573797757 : Int) * 162000951848826973020678520832 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.lo)) = N3.frac (40550767245248324735589573797757) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (129600761479061578416542816665600 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-43756039729482566854821420549337 : Int) * 129600761479061578416542816665600 - (7361033154234426597897184190803 : Int) * 1036806091832492627332342533324800) * (1036806091832492627332342533324800 : Int) = (-102644304963357979637998894075761 : Int) * 1036806091832492627332342533324800 * 129600761479061578416542816665600 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))) = N3.frac (-102644304963357979637998894075761) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-8751207945450730236435139066419 : Int) * 518403045916246313666171266662400 - (29444132615823248555265874154591 : Int) * 207361218366498525466468506664960) * (1036806091832492627332342533324800 : Int) = (-102644304958900148292707443641277 : Int) * 207361218366498525466468506664960 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))) = N3.frac (-102644304958900148292707443641277) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-102644304963357979637998894075761 : Int) * (32400190369765394604135704166400000000000000 : Int) = (-239503378247835285821997419510109 : Int) * 93750000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)))) = N3.frac (-239503378247835285821997419510109) (32400190369765394604135704166400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-102644304958900148292707443641277 : Int) * (97200571109296183812407112499200000000000000 : Int) = (-718510134712301038048952105488939 : Int) * 93750000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)))) = N3.frac (-718510134712301038048952105488939) (97200571109296183812407112499200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 32400190369765394604135704166400000000000000 + (-239503378247835285821997419510109 : Int) * 1) * (32400190369765394604135704166400000000000000 : Int) = (-239503378247835285821997419510109 : Int) * 1 * 32400190369765394604135704166400000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) = N3.frac (-239503378247835285821997419510109) (32400190369765394604135704166400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 97200571109296183812407112499200000000000000 + (-718510134712301038048952105488939 : Int) * 1) * (97200571109296183812407112499200000000000000 : Int) = (-718510134712301038048952105488939 : Int) * 1 * 97200571109296183812407112499200000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) = N3.frac (-718510134712301038048952105488939) (97200571109296183812407112499200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((29444132615823248555265874154591 : Int) * 207361218366498525466468506664960 - (28567442092859966660905579097471 : Int) * 518403045916246313666171266662400) * (1036806091832492627332342533324800 : Int) = (-83948945232653336193996147178173 : Int) * 518403045916246313666171266662400 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))) = N3.frac (-83948945232653336193996147178173) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (129600761479061578416542816665600 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((7361033154234426597897184190803 : Int) * 1036806091832492627332342533324800 - (142837210462070917631882170270113 : Int) * 129600761479061578416542816665600) * (1036806091832492627332342533324800 : Int) = (-83948945228195504848704696743689 : Int) * 129600761479061578416542816665600 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))) = N3.frac (-83948945228195504848704696743689) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-83948945232653336193996147178173 : Int) * (1 : Int) = (0 : Int) * 1 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-83948945228195504848704696743689 : Int) * (1 : Int) = (0 : Int) * 1 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-239503378247835285821997419510109 : Int) * 1 + (0 : Int) * 32400190369765394604135704166400000000000000) * (32400190369765394604135704166400000000000000 : Int) = (-239503378247835285821997419510109 : Int) * 32400190369765394604135704166400000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) = N3.frac (-239503378247835285821997419510109) (32400190369765394604135704166400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-718510134712301038048952105488939 : Int) * 1 + (0 : Int) * 97200571109296183812407112499200000000000000) * (97200571109296183812407112499200000000000000 : Int) = (-718510134712301038048952105488939 : Int) * 97200571109296183812407112499200000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) = N3.frac (-718510134712301038048952105488939) (97200571109296183812407112499200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((142837210462070917631882170270113 : Int) * 1036806091832492627332342533324800 - (205677496782102911351636578700607 : Int) * 1036806091832492627332342533324800) * (518403045916246313666171266662400 : Int) = (-31420143160015996859877204215247 : Int) * 1036806091832492627332342533324800 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))) = N3.frac (-31420143160015996859877204215247) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((28567442092859966660905579097471 : Int) * 207361218366498525466468506664960 - (41135499355974799135798170696673 : Int) * 207361218366498525466468506664960) * (103680609183249262733234253332480 : Int) = (-6284028631557416237446295799601 : Int) * 207361218366498525466468506664960 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))) = N3.frac (-6284028631557416237446295799601) (103680609183249262733234253332480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (2592015229581231568330856333312000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-31420143160015996859877204215247 : Int) * (2592015229581231568330856333312000000000000 : Int) = (-45120438405940031884021782763954519546497 : Int) * 15000000000 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)))) = N3.frac (-45120438405940031884021782763954519546497) (2592015229581231568330856333312000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (1555209137748738940998513799987200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-6284028631557416237446295799601 : Int) * (1555209137748738940998513799987200000000000 : Int) = (-27072263041643538021066119685948703005053 : Int) * 15000000000 * 103680609183249262733234253332480 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)))) = N3.frac (-27072263041643538021066119685948703005053) (1555209137748738940998513799987200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (2592015229581231568330856333312000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-239503378247835285821997419510109 : Int) * 2592015229581231568330856333312000000000000 + (-45120438405940031884021782763954519546497 : Int) * 32400190369765394604135704166400000000000000) * (64800380739530789208271408332800000000000000 : Int) = (-1128010960627507553596215140742857827682643 : Int) * 32400190369765394604135704166400000000000000 * 2592015229581231568330856333312000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) = N3.frac (-1128010960627507553596215140742857827682643) (64800380739530789208271408332800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (1555209137748738940998513799987200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-718510134712301038048952105488939 : Int) * 1555209137748738940998513799987200000000000 + (-27072263041643538021066119685948703005053 : Int) * 97200571109296183812407112499200000000000000) * (64800380739530789208271408332800000000000000 : Int) = (-1128010960547487507352622345613830695536501 : Int) * 97200571109296183812407112499200000000000000 * 1555209137748738940998513799987200000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) = N3.frac (-1128010960547487507352622345613830695536501) (64800380739530789208271408332800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((41135499355974799135798170696673 : Int) * 518403045916246313666171266662400 - (123615739209597918362766070417497 : Int) * 207361218366498525466468506664960) * (1036806091832492627332342533324800 : Int) = (-41553981639321841046541287351629 : Int) * 207361218366498525466468506664960 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))) = N3.frac (-41553981639321841046541287351629) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((205677496782102911351636578700607 : Int) * 1036806091832492627332342533324800 - (247231478416345220806742173009131 : Int) * 1036806091832492627332342533324800) * (259201522958123156833085633331200 : Int) = (-10388495408560577363776398577131 : Int) * 1036806091832492627332342533324800 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))) = N3.frac (-10388495408560577363776398577131) (259201522958123156833085633331200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-41553981639321841046541287351629 : Int) * (388802284437184735249628449996800000000000000 : Int) = (-8599144996675218420658161613411599758297741 : Int) * 375000000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)))) = N3.frac (-8599144996675218420658161613411599758297741) (388802284437184735249628449996800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-10388495408560577363776398577131 : Int) * (32400190369765394604135704166400000000000000 : Int) = (-716595416302005379109478772209345397285433 : Int) * 375000000000 * 259201522958123156833085633331200 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)))) = N3.frac (-716595416302005379109478772209345397285433) (32400190369765394604135704166400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-1128010960627507553596215140742857827682643 : Int) * 388802284437184735249628449996800000000000000 + (-8599144996675218420658161613411599758297741 : Int) * 64800380739530789208271408332800000000000000) * (388802284437184735249628449996800000000000000 : Int) = (-15367210760440263742235452457868746724393599 : Int) * 64800380739530789208271408332800000000000000 * 388802284437184735249628449996800000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) = N3.frac (-15367210760440263742235452457868746724393599) (388802284437184735249628449996800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-1128010960547487507352622345613830695536501 : Int) * 32400190369765394604135704166400000000000000 + (-716595416302005379109478772209345397285433 : Int) * 64800380739530789208271408332800000000000000) * (64800380739530789208271408332800000000000000 : Int) = (-2561201793151498265571579890032521490107367 : Int) * 64800380739530789208271408332800000000000000 * 32400190369765394604135704166400000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) = N3.frac (-2561201793151498265571579890032521490107367) (64800380739530789208271408332800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((247231478416345220806742173009131 : Int) * 103680609183249262733234253332480 - (26923241787779016346966750966607 : Int) * 1036806091832492627332342533324800) * (1036806091832492627332342533324800 : Int) = (-22000939461444942662925336656939 : Int) * 1036806091832492627332342533324800 * 103680609183249262733234253332480 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))) = N3.frac (-22000939461444942662925336656939) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((123615739209597918362766070417497 : Int) * 259201522958123156833085633331200 - (67308104468890311949255446112207 : Int) * 518403045916246313666171266662400) * (518403045916246313666171266662400 : Int) = (-11000469728182705535744821806917 : Int) * 518403045916246313666171266662400 * 259201522958123156833085633331200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))) = N3.frac (-11000469728182705535744821806917) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (7776045688743694704992568999936000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-22000939461444942662925336656939 : Int) * (7776045688743694704992568999936000000000000 : Int) = (-114780745663119895032139513010700070794943 : Int) * 7500000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)))) = N3.frac (-114780745663119895032139513010700070794943) (7776045688743694704992568999936000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (3888022844371847352496284499968000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-11000469728182705535744821806917 : Int) * (3888022844371847352496284499968000000000000 : Int) = (-57390372818309776433464735605311815500529 : Int) * 7500000000 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)))) = N3.frac (-57390372818309776433464735605311815500529) (3888022844371847352496284499968000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (7776045688743694704992568999936000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-15367210760440263742235452457868746724393599 : Int) * 7776045688743694704992568999936000000000000 + (-114780745663119895032139513010700070794943 : Int) * 388802284437184735249628449996800000000000000) * (388802284437184735249628449996800000000000000 : Int) = (-21106248043596258493842428108403750264140749 : Int) * 388802284437184735249628449996800000000000000 * 7776045688743694704992568999936000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))))) = N3.frac (-21106248043596258493842428108403750264140749) (388802284437184735249628449996800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (3888022844371847352496284499968000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (194401142218592367624814224998400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-2561201793151498265571579890032521490107367 : Int) * 3888022844371847352496284499968000000000000 + (-57390372818309776433464735605311815500529 : Int) * 64800380739530789208271408332800000000000000) * (194401142218592367624814224998400000000000000 : Int) = (-10553124020369983618387976450363155245348551 : Int) * 64800380739530789208271408332800000000000000 * 3888022844371847352496284499968000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))))) = N3.frac (-10553124020369983618387976450363155245348551) (194401142218592367624814224998400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((67308104468890311949255446112207 : Int) * 1036806091832492627332342533324800 - (274574995712456174290064584946621 : Int) * 259201522958123156833085633331200) * (1036806091832492627332342533324800 : Int) = (-5342577836894926493042800497793 : Int) * 259201522958123156833085633331200 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo))) = N3.frac (-5342577836894926493042800497793) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((26923241787779016346966750966607 : Int) * 1036806091832492627332342533324800 - (274574995709734501027240239729379 : Int) * 103680609183249262733234253332480) * (1036806091832492627332342533324800 : Int) = (-5342577831944337557572730063309 : Int) * 103680609183249262733234253332480 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi))) = N3.frac (-5342577831944337557572730063309) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-5342577836894926493042800497793 : Int) * (97200571109296183812407112499200000000000000 : Int) = (-429621802160041113746221350038402319221083 : Int) * 93750000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)))) = N3.frac (-429621802160041113746221350038402319221083) (97200571109296183812407112499200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-5342577831944337557572730063309 : Int) * (97200571109296183812407112499200000000000000 : Int) = (-429621801761940982097724616865823969226079 : Int) * 93750000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)))) = N3.frac (-429621801761940982097724616865823969226079) (97200571109296183812407112499200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-21106248043596258493842428108403750264140749 : Int) * 97200571109296183812407112499200000000000000 + (-429621802160041113746221350038402319221083 : Int) * 388802284437184735249628449996800000000000000) * (388802284437184735249628449996800000000000000 : Int) = (-22824735252236422948827313508557359541025081 : Int) * 388802284437184735249628449996800000000000000 * 97200571109296183812407112499200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo))))) = N3.frac (-22824735252236422948827313508557359541025081) (388802284437184735249628449996800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (194401142218592367624814224998400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-10553124020369983618387976450363155245348551 : Int) * 97200571109296183812407112499200000000000000 + (-429621801761940982097724616865823969226079 : Int) * 194401142218592367624814224998400000000000000) * (64800380739530789208271408332800000000000000 : Int) = (-3804122541297955194194475228031601061266903 : Int) * 194401142218592367624814224998400000000000000 * 97200571109296183812407112499200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi))))) = N3.frac (-3804122541297955194194475228031601061266903) (64800380739530789208271408332800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (2025011898110337162758481510400 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((274574995709734501027240239729379 : Int) * 2025011898110337162758481510400 - (520592539595440839231542166837 : Int) * 1036806091832492627332342533324800) * (207361218366498525466468506664960 : Int) = (1606323087373758268138130061767 : Int) * 1036806091832492627332342533324800 * 2025011898110337162758481510400 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo))) = N3.frac (1606323087373758268138130061767) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((274574995712456174290064584946621 : Int) * 518403045916246313666171266662400 - (133271690008433317535957282101651 : Int) * 1036806091832492627332342533324800) * (1036806091832492627332342533324800 : Int) = (8031615695589539218150020743319 : Int) * 1036806091832492627332342533324800 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi))) = N3.frac (8031615695589539218150020743319) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (19440114221859236762481422499840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (1606323087373758268138130061767 : Int) * (19440114221859236762481422499840000000000000 : Int) = (150592789439683514550575935022518119938233 : Int) * 93750000000 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)))) = N3.frac (150592789439683514550575935022518119938233) (19440114221859236762481422499840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (8031615695589539218150020743319 : Int) * (32400190369765394604135704166400000000000000 : Int) = (250987990484495895335324968489335409752227 : Int) * 93750000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)))) = N3.frac (250987990484495895335324968489335409752227) (32400190369765394604135704166400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (19440114221859236762481422499840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-22824735252236422948827313508557359541025081 : Int) * 19440114221859236762481422499840000000000000 + (150592789439683514550575935022518119938233 : Int) * 388802284437184735249628449996800000000000000) * (129600761479061578416542816665600000000000000 : Int) = (-6604293154480917552605264936035665714086807 : Int) * 388802284437184735249628449996800000000000000 * 19440114221859236762481422499840000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo))))) = N3.frac (-6604293154480917552605264936035665714086807) (129600761479061578416542816665600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-3804122541297955194194475228031601061266903 : Int) * 32400190369765394604135704166400000000000000 + (250987990484495895335324968489335409752227 : Int) * 64800380739530789208271408332800000000000000) * (64800380739530789208271408332800000000000000 : Int) = (-3302146560328963403523825291052930241762449 : Int) * 64800380739530789208271408332800000000000000 * 32400190369765394604135704166400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi))))) = N3.frac (-3302146560328963403523825291052930241762449) (64800380739530789208271408332800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((133271690008433317535957282101651 : Int) * 1036806091832492627332342533324800 - (248264543658563132923571188829137 : Int) * 518403045916246313666171266662400) * (207361218366498525466468506664960 : Int) = (3655767271660700429668675074833 : Int) * 518403045916246313666171266662400 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))) = N3.frac (3655767271660700429668675074833) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (2025011898110337162758481510400 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((520592539595440839231542166837 : Int) * 207361218366498525466468506664960 - (49652908731069740414113644722379 : Int) * 2025011898110337162758481510400) * (1036806091832492627332342533324800 : Int) = (18278836617517007615981365808649 : Int) * 2025011898110337162758481510400 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))) = N3.frac (18278836617517007615981365808649) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (19440114221859236762481422499840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (3655767271660700429668675074833 : Int) * (19440114221859236762481422499840000000000000 : Int) = (342728181714534898009777587835925074925167 : Int) * 93750000000 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo)))) = N3.frac (342728181714534898009777587835925074925167) (19440114221859236762481422499840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (18278836617517007615981365808649 : Int) * (32400190369765394604135704166400000000000000 : Int) = (571213644291313542460245345648287461397117 : Int) * 93750000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi)))) = N3.frac (571213644291313542460245345648287461397117) (32400190369765394604135704166400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (19440114221859236762481422499840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-6604293154480917552605264936035665714086807 : Int) * 19440114221859236762481422499840000000000000 + (342728181714534898009777587835925074925167 : Int) * 129600761479061578416542816665600000000000000) * (388802284437184735249628449996800000000000000 : Int) = (-12958315829152054697620243051388495643757081 : Int) * 129600761479061578416542816665600000000000000 * 19440114221859236762481422499840000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))))) = N3.frac (-12958315829152054697620243051388495643757081) (388802284437184735249628449996800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (64800380739530789208271408332800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (32400190369765394604135704166400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (12960076147906157841654281666560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-3302146560328963403523825291052930241762449 : Int) * 32400190369765394604135704166400000000000000 + (571213644291313542460245345648287461397117 : Int) * 64800380739530789208271408332800000000000000) * (12960076147906157841654281666560000000000000 : Int) = (-431943854349267263720666919951271063793643 : Int) * 64800380739530789208271408332800000000000000 * 32400190369765394604135704166400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))))) = N3.frac (-431943854349267263720666919951271063793643) (12960076147906157841654281666560000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-1569270133996498929564283395393273 : Int) * 1036806091832492627332342533324800 - (-798911712884986297893911740602243 : Int) * 1036806091832492627332342533324800) * (103680609183249262733234253332480 : Int) = (-77035842111151263167037165479103 : Int) * 1036806091832492627332342533324800 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo))) = N3.frac (-77035842111151263167037165479103) (103680609183249262733234253332480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-1569270133994270013891637670176031 : Int) * 207361218366498525466468506664960 - (-159782342577443042713311493163897 : Int) * 1036806091832492627332342533324800) * (518403045916246313666171266662400 : Int) = (-385179210553527400162540102178273 : Int) * 1036806091832492627332342533324800 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi))) = N3.frac (-385179210553527400162540102178273) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (6480038073953078920827140833280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-77035842111151263167037165479103 : Int) * (6480038073953078920827140833280000000000000 : Int) = (-3746744510849738776178906109406668198463491 : Int) * 187500000000 * 103680609183249262733234253332480 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)))) = N3.frac (-3746744510849738776178906109406668198463491) (6480038073953078920827140833280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-385179210553527400162540102178273 : Int) * (97200571109296183812407112499200000000000000 : Int) = (-56201167662420862471992260052913160938233943 : Int) * 187500000000 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)))) = N3.frac (-56201167662420862471992260052913160938233943) (97200571109296183812407112499200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (6480038073953078920827140833280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (6480038073953078920827140833280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 6480038073953078920827140833280000000000000 + (-3746744510849738776178906109406668198463491 : Int) * 1) * (6480038073953078920827140833280000000000000 : Int) = (-3746744510849738776178906109406668198463491 : Int) * 1 * 6480038073953078920827140833280000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo))))) = N3.frac (-3746744510849738776178906109406668198463491) (6480038073953078920827140833280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 97200571109296183812407112499200000000000000 + (-56201167662420862471992260052913160938233943 : Int) * 1) * (97200571109296183812407112499200000000000000 : Int) = (-56201167662420862471992260052913160938233943 : Int) * 1 * 97200571109296183812407112499200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi))))) = N3.frac (-56201167662420862471992260052913160938233943) (97200571109296183812407112499200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (64800380739530789208271408332800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-129029276078754050462552247235721 : Int) * 1036806091832492627332342533324800 - (-1569270133994270013891637670176031 : Int) * 64800380739530789208271408332800) * (207361218366498525466468506664960 : Int) = (-99039656653158958701839657119101 : Int) * 64800380739530789208271408332800 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo))) = N3.frac (-99039656653158958701839657119101) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-1032234208628917945864095115277147 : Int) * 1036806091832492627332342533324800 - (-1569270133996498929564283395393273 : Int) * 518403045916246313666171266662400) * (1036806091832492627332342533324800 : Int) = (-495198283261336962163906835161021 : Int) * 518403045916246313666171266662400 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi))) = N3.frac (-495198283261336962163906835161021) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (20736121836649852546646850666496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-99039656653158958701839657119101 : Int) * (20736121836649852546646850666496000000000000 : Int) = (-2152721605435631674791136007505593984588227 : Int) * 300000000000 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)))) = N3.frac (-2152721605435631674791136007505593984588227) (20736121836649852546646850666496000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (311041827549747788199702759997440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-495198283261336962163906835161021 : Int) * (311041827549747788199702759997440000000000000 : Int) = (-32290824081243789445804844124800652180760201 : Int) * 300000000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)))) = N3.frac (-32290824081243789445804844124800652180760201) (311041827549747788199702759997440000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (6480038073953078920827140833280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (20736121836649852546646850666496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (103680609183249262733234253332480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-3746744510849738776178906109406668198463491 : Int) * 20736121836649852546646850666496000000000000 + (-2152721605435631674791136007505593984588227 : Int) * 6480038073953078920827140833280000000000000) * (103680609183249262733234253332480000000000000 : Int) = (-70711520200773978792818177788034661098356991 : Int) * 6480038073953078920827140833280000000000000 * 20736121836649852546646850666496000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo))))) = N3.frac (-70711520200773978792818177788034661098356991) (103680609183249262733234253332480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (97200571109296183812407112499200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (311041827549747788199702759997440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (518403045916246313666171266662400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-56201167662420862471992260052913160938233943 : Int) * 311041827549747788199702759997440000000000000 + (-32290824081243789445804844124800652180760201 : Int) * 97200571109296183812407112499200000000000000) * (518403045916246313666171266662400000000000000 : Int) = (-353557601001650915593633460490204611971848031 : Int) * 97200571109296183812407112499200000000000000 * 311041827549747788199702759997440000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi))))) = N3.frac (-353557601001650915593633460490204611971848031) (518403045916246313666171266662400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-2415386395657964697477054124544587 : Int) * 518403045916246313666171266662400 - (-1032234208628917945864095115277147 : Int) * 1036806091832492627332342533324800) * (1036806091832492627332342533324800 : Int) = (-350917978400128805748863893990293 : Int) * 1036806091832492627332342533324800 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo))) = N3.frac (-350917978400128805748863893990293) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (64800380739530789208271408332800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-483077279131147156360881679865469 : Int) * 64800380739530789208271408332800 - (-129029276078754050462552247235721 : Int) * 207361218366498525466468506664960) * (1036806091832492627332342533324800 : Int) = (-350917978395670974403572443555809 : Int) * 207361218366498525466468506664960 * 64800380739530789208271408332800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi))) = N3.frac (-350917978395670974403572443555809) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (518403045916246313666171266662400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-350917978400128805748863893990293 : Int) * (518403045916246313666171266662400000000000000 : Int) = (-782258843944731608617507503558326929436577 : Int) * 500000000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)))) = N3.frac (-782258843944731608617507503558326929436577) (518403045916246313666171266662400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (518403045916246313666171266662400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-350917978395670974403572443555809 : Int) * (518403045916246313666171266662400000000000000 : Int) = (-782258843934794306429210736285020449373501 : Int) * 500000000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)))) = N3.frac (-782258843934794306429210736285020449373501) (518403045916246313666171266662400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (103680609183249262733234253332480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (518403045916246313666171266662400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-70711520200773978792818177788034661098356991 : Int) * 518403045916246313666171266662400000000000000 + (-782258843944731608617507503558326929436577 : Int) * 103680609183249262733234253332480000000000000) * (129600761479061578416542816665600000000000000 : Int) = (-88584964961953656393177099110932908105305383 : Int) * 103680609183249262733234253332480000000000000 * 518403045916246313666171266662400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo))))) = N3.frac (-88584964961953656393177099110932908105305383) (129600761479061578416542816665600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (518403045916246313666171266662400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (518403045916246313666171266662400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-353557601001650915593633460490204611971848031 : Int) * 518403045916246313666171266662400000000000000 + (-782258843934794306429210736285020449373501 : Int) * 518403045916246313666171266662400000000000000) * (129600761479061578416542816665600000000000000 : Int) = (-88584964961396427475015667806622408105305383 : Int) * 518403045916246313666171266662400000000000000 * 518403045916246313666171266662400000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi))))) = N3.frac (-88584964961396427475015667806622408105305383) (129600761479061578416542816665600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-2684296229441556224059272234651421 : Int) * 207361218366498525466468506664960 - (-483077279131147156360881679865469 : Int) * 1036806091832492627332342533324800) * (259201522958123156833085633331200 : Int) = (-67227458446455110563715958831019 : Int) * 1036806091832492627332342533324800 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo))) = N3.frac (-67227458446455110563715958831019) (259201522958123156833085633331200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (129600761479061578416542816665600 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-2684296229434399732484840309434179 : Int) * 1036806091832492627332342533324800 - (-2415386395657964697477054124544587 : Int) * 1036806091832492627332342533324800) * (129600761479061578416542816665600 : Int) = (-33613729222054379375973273111199 : Int) * 1036806091832492627332342533324800 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi))) = N3.frac (-33613729222054379375973273111199) (129600761479061578416542816665600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-67227458446455110563715958831019 : Int) * (1 : Int) = (0 : Int) * 1 * 259201522958123156833085633331200 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (129600761479061578416542816665600 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-33613729222054379375973273111199 : Int) * (1 : Int) = (0 : Int) * 1 * 129600761479061578416542816665600 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-88584964961953656393177099110932908105305383 : Int) * 1 + (0 : Int) * 129600761479061578416542816665600000000000000) * (129600761479061578416542816665600000000000000 : Int) = (-88584964961953656393177099110932908105305383 : Int) * 129600761479061578416542816665600000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo))))) = N3.frac (-88584964961953656393177099110932908105305383) (129600761479061578416542816665600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-88584964961396427475015667806622408105305383 : Int) * 1 + (0 : Int) * 129600761479061578416542816665600000000000000) * (129600761479061578416542816665600000000000000 : Int) = (-88584964961396427475015667806622408105305383 : Int) * 129600761479061578416542816665600000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi))))) = N3.frac (-88584964961396427475015667806622408105305383) (129600761479061578416542816665600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-43756039729482566854821420549337 : Int) * 1036806091832492627332342533324800 - (248264543658563132923571188829137 : Int) * 1036806091832492627332342533324800) * (518403045916246313666171266662400 : Int) = (-146010291694022849889196304689237 : Int) * 1036806091832492627332342533324800 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))) = N3.frac (-146010291694022849889196304689237) (518403045916246313666171266662400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-8751207945450730236435139066419 : Int) * 207361218366498525466468506664960 - (49652908731069740414113644722379 : Int) * 207361218366498525466468506664960) * (103680609183249262733234253332480 : Int) = (-29202058338260235325274391894399 : Int) * 207361218366498525466468506664960 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))) = N3.frac (-29202058338260235325274391894399) (103680609183249262733234253332480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-71785390951028441781888617297741 : Int) * 1036806091832492627332342533324800 - (40550767245248324735589573797757 : Int) * 259201522958123156833085633331200) * (1036806091832492627332342533324800 : Int) = (-327692331049362091863144042988721 : Int) * 259201522958123156833085633331200 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.lo))) = N3.frac (-327692331049362091863144042988721) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-143570781900942425727454371986861 : Int) * 207361218366498525466468506664960 - (8110153448603881812588769716103 : Int) * 518403045916246313666171266662400) * (1036806091832492627332342533324800 : Int) = (-327692331044904260517852592554237 : Int) * 518403045916246313666171266662400 * 207361218366498525466468506664960 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.hi))) = N3.frac (-327692331044904260517852592554237) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-146010291694022849889196304689237 : Int) * 1036806091832492627332342533324800 + (-327692331049362091863144042988721 : Int) * 518403045916246313666171266662400) * (207361218366498525466468506664960 : Int) = (-123942582887481558328307330473439 : Int) * 518403045916246313666171266662400 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.lo)))) = N3.frac (-123942582887481558328307330473439) (207361218366498525466468506664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (103680609183249262733234253332480 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-29202058338260235325274391894399 : Int) * 1036806091832492627332342533324800 + (-327692331044904260517852592554237 : Int) * 103680609183249262733234253332480) * (1036806091832492627332342533324800 : Int) = (-619712914427506613770596511498227 : Int) * 103680609183249262733234253332480 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.hi)))) = N3.frac (-619712914427506613770596511498227) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (1544961470115918855864320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-4927575901786200000 : Int) * (157148464642155793327314923 : Int) * (1544961470115918855864320000000000000000 : Int) = (-3871804936866937993944382521632028077313 : Int) * 4714848236437740649 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G020082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-3871804936866937993944382521632028077313) (1544961470115918855864320000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (12359691760927350846914560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-4927575901786200000 : Int) * (1257187716482548928405104471 : Int) * (12359691760927350846914560000000000000000 : Int) = (-30974439478805147846804735620995232530501 : Int) * 4714848236437740649 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G020082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-30974439478805147846804735620995232530501) (12359691760927350846914560000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (518403045916246313666171266662400 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-159782342577443042713311493163897 : Int) * 518403045916246313666171266662400 - (-143570781900942425727454371986861 : Int) * 207361218366498525466468506664960) * (1036806091832492627332342533324800 : Int) = (-511770149085330362111648721845763 : Int) * 207361218366498525466468506664960 * 518403045916246313666171266662400 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo))) = N3.frac (-511770149085330362111648721845763) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (259201522958123156833085633331200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-798911712884986297893911740602243 : Int) * 259201522958123156833085633331200 - (-71785390951028441781888617297741 : Int) * 1036806091832492627332342533324800) * (1036806091832492627332342533324800 : Int) = (-511770149080872530766357271411279 : Int) * 1036806091832492627332342533324800 * 259201522958123156833085633331200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi))) = N3.frac (-511770149080872530766357271411279) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (1544961470115918855864320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (6328162181594803633620254720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-3871804936866937993944382521632028077313 : Int) * 1036806091832492627332342533324800 + (-511770149085330362111648721845763 : Int) * 1544961470115918855864320000000000000000) * (6328162181594803633620254720000000000000000 : Int) = (-18982510122757871346631546776901680315220923 : Int) * 1544961470115918855864320000000000000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)))) = N3.frac (-18982510122757871346631546776901680315220923) (6328162181594803633620254720000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (12359691760927350846914560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (6328162181594803633620254720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-30974439478805147846804735620995232530501 : Int) * 1036806091832492627332342533324800 + (-511770149080872530766357271411279 : Int) * 12359691760927350846914560000000000000000) * (6328162181594803633620254720000000000000000 : Int) = (-18982510114471920577729779468340666233350887 : Int) * 12359691760927350846914560000000000000000 * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)))) = N3.frac (-18982510114471920577729779468340666233350887) (6328162181594803633620254720000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (6328162181594803633620254720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (6328162181594803633620254720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-18982510122757871346631546776901680315220923 : Int) * 1 + (0 : Int) * 6328162181594803633620254720000000000000000) * (6328162181594803633620254720000000000000000 : Int) = (-18982510122757871346631546776901680315220923 : Int) * 6328162181594803633620254720000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)))) + (0 : Rat)) = N3.frac (-18982510122757871346631546776901680315220923) (6328162181594803633620254720000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (6328162181594803633620254720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (6328162181594803633620254720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-18982510114471920577729779468340666233350887 : Int) * 1 + (0 : Int) * 6328162181594803633620254720000000000000000) * (6328162181594803633620254720000000000000000 : Int) = (-18982510114471920577729779468340666233350887 : Int) * 6328162181594803633620254720000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)))) + (0 : Rat)) = N3.frac (-18982510114471920577729779468340666233350887) (6328162181594803633620254720000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (207361218366498525466468506664960 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (6328162181594803633620254720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (1582040545398700908405063680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-123942582887481558328307330473439 : Int) * 6328162181594803633620254720000000000000000 - (-18982510114471920577729779468340666233350887 : Int) * 207361218366498525466468506664960) * (1582040545398700908405063680000000000000000 : Int) = (3800020664547228509237229027901824578357253 : Int) * 207361218366498525466468506664960 * 6328162181594803633620254720000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.lo)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)))) + (0 : Rat))) = N3.frac (3800020664547228509237229027901824578357253) (1582040545398700908405063680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (6328162181594803633620254720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (395510136349675227101265920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-619712914427506613770596511498227 : Int) * 6328162181594803633620254720000000000000000 - (-18982510122757871346631546776901680315220923 : Int) * 1036806091832492627332342533324800) * (395510136349675227101265920000000000000000 : Int) = (950005166658456049980741925212609978807753 : Int) * 1036806091832492627332342533324800 * 6328162181594803633620254720000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.hi)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)))) + (0 : Rat))) = N3.frac (950005166658456049980741925212609978807753) (395510136349675227101265920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (388802284437184735249628449996800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (194401142218592367624814224998400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-12958315829152054697620243051388495643757081 : Int) * (194401142218592367624814224998400000000000000 : Int) = (-12958315829152054697620243051388495643757081 : Int) * 1 * 388802284437184735249628449996800000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo)))))) = N3.frac (-12958315829152054697620243051388495643757081) (194401142218592367624814224998400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (12960076147906157841654281666560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (6480038073953078920827140833280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-431943854349267263720666919951271063793643 : Int) * (6480038073953078920827140833280000000000000 : Int) = (-431943854349267263720666919951271063793643 : Int) * 1 * 12960076147906157841654281666560000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi)))))) = N3.frac (-431943854349267263720666919951271063793643) (6480038073953078920827140833280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (1582040545398700908405063680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (6480038073953078920827140833280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (810004759244134865103392604160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((3800020664547228509237229027901824578357253 : Int) * 6480038073953078920827140833280000000000000 - (-431943854349267263720666919951271063793643 : Int) * 1582040545398700908405063680000000000000000) * (810004759244134865103392604160000000000000000 : Int) = (1999603562041839404694544627279643067093118911 : Int) * 1582040545398700908405063680000000000000000 * 6480038073953078920827140833280000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.lo)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))))))) = N3.frac (1999603562041839404694544627279643067093118911) (810004759244134865103392604160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (395510136349675227101265920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (194401142218592367624814224998400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (4860028555464809190620355624960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((950005166658456049980741925212609978807753 : Int) * 194401142218592367624814224998400000000000000 - (-12958315829152054697620243051388495643757081 : Int) * 395510136349675227101265920000000000000000) * (4860028555464809190620355624960000000000000000 : Int) = (11997621383627909309603862853297263810683595889 : Int) * 395510136349675227101265920000000000000000 * 194401142218592367624814224998400000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.hi)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))))))) = N3.frac (11997621383627909309603862853297263810683595889) (4860028555464809190620355624960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (810004759244134865103392604160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (3240019036976539460413570416640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((1999603562041839404694544627279643067093118911 : Int) * 129600761479061578416542816665600000000000000 - (-88584964961396427475015667806622408105305383 : Int) * 810004759244134865103392604160000000000000000) * (3240019036976539460413570416640000000000000000 : Int) = (10213038372202268305653570204284132471005110219 : Int) * 810004759244134865103392604160000000000000000 * 129600761479061578416542816665600000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.lo)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)))))) = N3.frac (10213038372202268305653570204284132471005110219) (3240019036976539460413570416640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (4860028555464809190620355624960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (129600761479061578416542816665600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (9720057110929618381240711249920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((11997621383627909309603862853297263810683595889 : Int) * 129600761479061578416542816665600000000000000 - (-88584964961953656393177099110932908105305383 : Int) * 4860028555464809190620355624960000000000000000) * (9720057110929618381240711249920000000000000000 : Int) = (30639115139402342848696008139914495729265095503 : Int) * 4860028555464809190620355624960000000000000000 * 129600761479061578416542816665600000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.hi)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)))))) = N3.frac (30639115139402342848696008139914495729265095503) (9720057110929618381240711249920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (38762528619 : Int) * (137438953472 : Int) = (38762528619 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G020082FS48.d.lo) = N3.frac (38762528619) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (155050115333 : Int) * (549755813888 : Int) = (155050115333 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G020082FS48.d.hi) = N3.frac (155050115333) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (3240019036976539460413570416640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (3240019036976539460413570416640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((10213038372202268305653570204284132471005110219 : Int) * 549755813888 - (155050115333 : Int) * 3240019036976539460413570416640000000000000000) * (3240019036976539460413570416640000000000000000 : Int) = (9299241168655689129776829865387882471005110219 : Int) * 3240019036976539460413570416640000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.lo)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G020082FS48.d.hi)) = N3.frac (9299241168655689129776829865387882471005110219) (3240019036976539460413570416640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (9720057110929618381240711249920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (9720057110929618381240711249920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((30639115139402342848696008139914495729265095503 : Int) * 137438953472 - (38762528619 : Int) * 9720057110929618381240711249920000000000000000) * (9720057110929618381240711249920000000000000000 : Int) = (27897723543914948840917576133949495729265095503 : Int) * 9720057110929618381240711249920000000000000000 * 137438953472 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.hi)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G020082FS48.d.lo)) = N3.frac (27897723543914948840917576133949495729265095503) (9720057110929618381240711249920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G020082D.lo = N3.frac (9299241168655689129776829865387882471005110219) (3240019036976539460413570416640000000000000000) := by simp only [q11EdgeS005G020082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G020082D.hi = N3.frac (27897723543914948840917576133949495729265095503) (9720057110929618381240711249920000000000000000) := by simp only [q11EdgeS005G020082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (3240019036976539460413570416640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (3240019036976539460413570416640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (9299241168655689129776829865387882471005110219 : Int) * 3240019036976539460413570416640000000000000000 = (9299241168655689129776829865387882471005110219 : Int) * 3240019036976539460413570416640000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.lo)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G020082FS48.d.hi)) = q11EdgeS005G020082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (9720057110929618381240711249920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (9720057110929618381240711249920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (27897723543914948840917576133949495729265095503 : Int) * 9720057110929618381240711249920000000000000000 = (27897723543914948840917576133949495729265095503 : Int) * 9720057110929618381240711249920000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E2.l.hi) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E2.a.hi)))) - (((q11EdgeS005G020082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * q11EdgeS005G020082E0.l.lo) + (q11EdgeS005G020082Yp * q11EdgeS005G020082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 0 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 5 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 6 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 7 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082PE.getD 8 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 0 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 1 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 2 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 4 dflt).l.hi) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G020082Xp * (q11EdgeS005G020082FE.getD 3 dflt).l.lo) + (q11EdgeS005G020082Yp * (q11EdgeS005G020082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G020082FS48.d.lo)) = q11EdgeS005G020082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G020082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G020082C q11LiteralS005G020082S = q11EdgeS005G020082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G020082C q11LiteralS005G020082S q11EdgeS005G020082X q11EdgeS005G020082Y q11EdgeS005G020082PE q11EdgeS005G020082FE q11EdgeS005G020082E0 q11EdgeS005G020082E2 q11LiteralS005G020082FS48 q11EdgeS005G020082W
    q11EdgeS005G020082X_exact q11EdgeS005G020082Y_exact q11EdgeS005G020082PE_exact q11EdgeS005G020082FE_exact q11EdgeS005G020082E0_exact q11EdgeS005G020082E2_exact q11LiteralS005G020082FS48_exact q11EdgeS005G020082WCore_exact
theorem q11EdgeS005G020082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G020082C q11LiteralS005G020082S = (q11EdgeS005G020082W, q11EdgeS005G020082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G020082C q11LiteralS005G020082S q11EdgeS005G020082X q11EdgeS005G020082Y q11EdgeS005G020082Xp q11EdgeS005G020082Yp q11EdgeS005G020082PE q11EdgeS005G020082FE q11EdgeS005G020082E0 q11EdgeS005G020082E2 q11LiteralS005G020082FS48 q11EdgeS005G020082W q11EdgeS005G020082D
    q11EdgeS005G020082X_exact q11EdgeS005G020082Y_exact q11EdgeS005G020082Xp_exact q11EdgeS005G020082Yp_exact q11EdgeS005G020082PE_exact q11EdgeS005G020082FE_exact q11EdgeS005G020082E0_exact q11EdgeS005G020082E2_exact q11LiteralS005G020082FS48_exact q11EdgeS005G020082WCore_exact q11EdgeS005G020082DCore_exact
def q11EdgeS005G020082TAtanMagnitude : Rat := ((1927394157 : Rat) / 1000000000)
def q11EdgeS005G020082TAtanReduced : Rat := ((1000000000 : Rat) / 1927394157)
def q11EdgeS005G020082TAtanRatio : Rat := ((72605843 : Rat) / 4854788314)
def q11EdgeS005G020082TAtanDown : Rat := ((16443758915 : Rat) / 1099511627776)
def q11EdgeS005G020082TAtanUp : Rat := ((4110939729 : Rat) / 274877906944)
def q11EdgeS005G020082TAtanIndex : Nat := 2
theorem q11EdgeS005G020082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G020082T = q11EdgeS005G020082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G020082T = N3.frac (1927394157) (1000000000) := by simp only [q11LiteralS005G020082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (1927394157 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G020082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082TAtanMagnitude = N3.frac (1927394157) (1000000000) := by simp only [q11EdgeS005G020082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1927394157 : Int) * 1000000000 = (1927394157 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G020082T = q11EdgeS005G020082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G020082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082TAtanMagnitude = q11EdgeS005G020082TAtanReduced := by
  have hBridge1 : q11EdgeS005G020082TAtanMagnitude = N3.frac (1927394157) (1000000000) := by simp only [q11EdgeS005G020082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G020082TAtanReduced = N3.frac (1000000000) (1927394157) := by simp only [q11EdgeS005G020082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (1927394157 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G020082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (1927394157 : Int) = (1000000000 : Int) * 1 * (1927394157 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G020082TAtanMagnitude) = N3.frac (1000000000) (1927394157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G020082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G020082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G020082TAtanMagnitude) = N3.frac (1000000000) (1927394157) := hBridge14.trans hBridge13
  have hInt16 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 1927394157 = (1000000000 : Int) * 1927394157 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G020082TAtanMagnitude) = q11EdgeS005G020082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G020082TAtanIndex_exact : atIdx q11EdgeS005G020082TAtanReduced = q11EdgeS005G020082TAtanIndex := by
  have hBridge1 : q11EdgeS005G020082TAtanReduced = N3.frac (1000000000) (1927394157) := by simp only [q11EdgeS005G020082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (1927394157 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 1927394157 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (1927394157 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 1927394157 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (1927394157 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1000000000 : Int) * 8 < (5 : Int) * 1927394157 := by decide +kernel
  have hBridge37 : q11EdgeS005G020082TAtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge25] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_pos hBridge37, q11EdgeS005G020082TAtanIndex]
theorem q11EdgeS005G020082TAtanRatio_exact : (q11EdgeS005G020082TAtanReduced - (q11EdgeS005G020082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082TAtanReduced * ((q11EdgeS005G020082TAtanIndex : Rat) / 4)) = q11EdgeS005G020082TAtanRatio := by
  have hBridge1 : q11EdgeS005G020082TAtanReduced = N3.frac (1000000000) (1927394157) := by simp only [q11EdgeS005G020082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G020082TAtanRatio = N3.frac (72605843) (4854788314) := by simp only [q11EdgeS005G020082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge5 : (q11EdgeS005G020082TAtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G020082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G020082TAtanIndex : Rat) = N3.frac (2) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G020082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3854788314 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 2 - (1 : Int) * 1927394157) * (3854788314 : Int) = (72605843 : Int) * 1927394157 * 2 := by decide +kernel
  have hBridge18 : (q11EdgeS005G020082TAtanReduced - ((q11EdgeS005G020082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (72605843) (3854788314) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (1 : Int) * (1927394157 : Int) = (500000000 : Int) * 1927394157 * 2 := by decide +kernel
  have hBridge23 : (q11EdgeS005G020082TAtanReduced * ((q11EdgeS005G020082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (500000000) (1927394157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1927394157 + (500000000 : Int) * 1) * (1927394157 : Int) = (2427394157 : Int) * 1 * 1927394157 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G020082TAtanReduced * ((q11EdgeS005G020082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (2427394157) (1927394157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3854788314 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1927394157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4854788314 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2427394157 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (72605843 : Int) * 1927394157 * (4854788314 : Int) = (72605843 : Int) * 3854788314 * (2427394157 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G020082TAtanReduced - ((q11EdgeS005G020082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082TAtanReduced * ((q11EdgeS005G020082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (72605843) (4854788314) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (4854788314 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4854788314 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (72605843 : Int) * 4854788314 = (72605843 : Int) * 4854788314 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082TAtanReduced - ((q11EdgeS005G020082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082TAtanReduced * ((q11EdgeS005G020082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082TAtanDown_exact : rdn q11EdgeS005G020082TAtanRatio = q11EdgeS005G020082TAtanDown := by
  have hBridge1 : q11EdgeS005G020082TAtanRatio = N3.frac (72605843) (4854788314) := by simp only [q11EdgeS005G020082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (4854788314 : Nat) := by decide +kernel
  have hInt3 : (16443758915 : Int) * 4854788314 ≤ (72605843 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (72605843 : Int) * 1099511627776 < ((16443758915 : Int)+1) * 4854788314 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G020082TAtanRatio * (1099511627776 : Rat)⌋ = (16443758915 : Int) := N3.floor_mul (16443758915 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G020082TAtanRatio) = N3.frac (16443758915) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16443758915 : Int) * 1099511627776 = (16443758915 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G020082TAtanRatio) = q11EdgeS005G020082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G020082TAtanUp_exact : rup q11EdgeS005G020082TAtanRatio = q11EdgeS005G020082TAtanUp := by
  have hBridge1 : q11EdgeS005G020082TAtanRatio = N3.frac (72605843) (4854788314) := by simp only [q11EdgeS005G020082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G020082TAtanRatio) = N3.frac (-72605843) (4854788314) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (72605843) (4854788314))
  have hInt3 : 0 < (4854788314 : Nat) := by decide +kernel
  have hInt4 : (-16443758916 : Int) * 4854788314 ≤ (-72605843 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-72605843 : Int) * 1099511627776 < ((-16443758916 : Int)+1) * 4854788314 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G020082TAtanRatio) * (1099511627776 : Rat)⌋ = (-16443758916 : Int) := N3.floor_mul (-16443758916 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G020082TAtanRatio) = N3.frac (16443758916) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082TAtanUp = N3.frac (4110939729) (274877906944) := by simp only [q11EdgeS005G020082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16443758916 : Int) * 274877906944 = (4110939729 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G020082TAtanRatio) = q11EdgeS005G020082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G020082TAtanH0 : Rat := ((1789365765917393251599974789142131548429181448525633752053346571866454645849199291117112653052026638054768295883625420591593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G020082TAtanH1 : Rat := ((493346799653793121671294592855010627586159353566157920648743640512401717002329006603307159668416671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G020082TAtanH2 : Rat := ((1224229432864654576167313420835982908022427506136221999911785636181210240893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G020082TAtanH3 : Rat := ((144663496159246378932004813107250030733195169090799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G020082TAtanH4 : Rat := ((13295750440895629143972911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082TAtanP1 : Rat := ((270397207254641977225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082TAtanP2 : Rat := ((73114649691109807918037757715057418700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082TAtanP3 : Rat := ((19769997085877563752801331599533323228046288406706840343265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082TAtanP4 : Rat := ((5345751999453703530402269448673975315409977765954736150320371035050931463375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082TAtanP5 : Rat := ((1445476411328199819322201432213469570911353776563100093284562786252235068006117383945856516156728515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082TAtanP6 : Rat := ((390852784775607362895338090754015131792483205585803795351083906348305372357233384825666310234947140502555366581289306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082TAtanH6_exact : hsum (-q11EdgeS005G020082TAtanDown ^ 2) 6 0 = q11EdgeS005G020082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G020082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G020082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G020082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G020082TAtanH5_exact : hsum (-q11EdgeS005G020082TAtanDown ^ 2) 5 1 = q11EdgeS005G020082TAtanH5 := by
  have hBridge1 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (-270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-270397207254641977225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH6)) = q11EdgeS005G020082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G020082TAtanDown ^ 2) 5 0 q11EdgeS005G020082TAtanH6 q11EdgeS005G020082TAtanH5
    q11EdgeS005G020082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_a70c0643e13d4fee : q11EdgeS005G020082TAtanH4 = N3.frac (13295750440895629143972911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanH4_exact : hsum (-q11EdgeS005G020082TAtanDown ^ 2) 4 2 = q11EdgeS005G020082TAtanH4 := by
  have hBridge1 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (-270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-270397207254641977225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-270397207254641977225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH5) = N3.frac (-270397207254641977225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-270397207254641977225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295750440895629143972911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH5)) = N3.frac (13295750440895629143972911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082TAtanH4 = N3.frac (13295750440895629143972911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a70c0643e13d4fee
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13295750440895629143972911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295750440895629143972911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH5)) = q11EdgeS005G020082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G020082TAtanDown ^ 2) 4 1 q11EdgeS005G020082TAtanH5 q11EdgeS005G020082TAtanH4
    q11EdgeS005G020082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_38f642e937bd621d : q11EdgeS005G020082TAtanH3 = N3.frac (144663496159246378932004813107250030733195169090799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanH3_exact : hsum (-q11EdgeS005G020082TAtanDown ^ 2) 3 3 = q11EdgeS005G020082TAtanH3 := by
  have hBridge1 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (-270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082TAtanH4 = N3.frac (13295750440895629143972911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a70c0643e13d4fee
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-270397207254641977225 : Int) * (13295750440895629143972911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3595133787572852879997904523141173248878951975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH4) = N3.frac (-3595133787572852879997904523141173248878951975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3595133787572852879997904523141173248878951975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144663496159246378932004813107250030733195169090799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH4)) = N3.frac (144663496159246378932004813107250030733195169090799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082TAtanH3 = N3.frac (144663496159246378932004813107250030733195169090799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38f642e937bd621d
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (144663496159246378932004813107250030733195169090799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144663496159246378932004813107250030733195169090799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH4)) = q11EdgeS005G020082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G020082TAtanDown ^ 2) 3 2 q11EdgeS005G020082TAtanH4 q11EdgeS005G020082TAtanH3
    q11EdgeS005G020082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_31be8f4406ef2f6a : q11EdgeS005G020082TAtanH2 = N3.frac (1224229432864654576167313420835982908022427506136221999911785636181210240893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanH2_exact : hsum (-q11EdgeS005G020082TAtanDown ^ 2) 2 4 = q11EdgeS005G020082TAtanH2 := by
  have hBridge1 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (-270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082TAtanH3 = N3.frac (144663496159246378932004813107250030733195169090799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38f642e937bd621d
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-270397207254641977225 : Int) * (144663496159246378932004813107250030733195169090799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-39116605353152846782349435771924689203766879716387613297492262915052775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH3) = N3.frac (-39116605353152846782349435771924689203766879716387613297492262915052775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-39116605353152846782349435771924689203766879716387613297492262915052775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224229432864654576167313420835982908022427506136221999911785636181210240893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH3)) = N3.frac (1224229432864654576167313420835982908022427506136221999911785636181210240893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082TAtanH2 = N3.frac (1224229432864654576167313420835982908022427506136221999911785636181210240893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31be8f4406ef2f6a
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1224229432864654576167313420835982908022427506136221999911785636181210240893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224229432864654576167313420835982908022427506136221999911785636181210240893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH3)) = q11EdgeS005G020082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G020082TAtanDown ^ 2) 2 3 q11EdgeS005G020082TAtanH3 q11EdgeS005G020082TAtanH2
    q11EdgeS005G020082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_c4de1cf9d1b6642e : q11EdgeS005G020082TAtanH1 = N3.frac (493346799653793121671294592855010627586159353566157920648743640512401717002329006603307159668416671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanH1_exact : hsum (-q11EdgeS005G020082TAtanDown ^ 2) 1 5 = q11EdgeS005G020082TAtanH1 := by
  have hBridge1 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (-270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082TAtanH2 = N3.frac (1224229432864654576167313420835982908022427506136221999911785636181210240893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31be8f4406ef2f6a
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-270397207254641977225 : Int) * (1224229432864654576167313420835982908022427506136221999911785636181210240893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-66205643937107361955421270155910887065391098228869209022970894531039652998960451997082413932385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH2) = N3.frac (-66205643937107361955421270155910887065391098228869209022970894531039652998960451997082413932385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-66205643937107361955421270155910887065391098228869209022970894531039652998960451997082413932385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493346799653793121671294592855010627586159353566157920648743640512401717002329006603307159668416671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH2)) = N3.frac (493346799653793121671294592855010627586159353566157920648743640512401717002329006603307159668416671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082TAtanH1 = N3.frac (493346799653793121671294592855010627586159353566157920648743640512401717002329006603307159668416671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4de1cf9d1b6642e
  have hInt23 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (493346799653793121671294592855010627586159353566157920648743640512401717002329006603307159668416671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493346799653793121671294592855010627586159353566157920648743640512401717002329006603307159668416671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH2)) = q11EdgeS005G020082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G020082TAtanDown ^ 2) 1 4 q11EdgeS005G020082TAtanH2 q11EdgeS005G020082TAtanH1
    q11EdgeS005G020082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_19355716926112ae : q11EdgeS005G020082TAtanH0 = N3.frac (1789365765917393251599974789142131548429181448525633752053346571866454645849199291117112653052026638054768295883625420591593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanH0_exact : hsum (-q11EdgeS005G020082TAtanDown ^ 2) 0 6 = q11EdgeS005G020082TAtanH0 := by
  have hBridge1 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (-270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082TAtanH1 = N3.frac (493346799653793121671294592855010627586159353566157920648743640512401717002329006603307159668416671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4de1cf9d1b6642e
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-270397207254641977225 : Int) * (493346799653793121671294592855010627586159353566157920648743640512401717002329006603307159668416671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-133399596834401031577197055955680481304665905018142338300362216214156208471656761231576771108879130312602293488592317975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH1) = N3.frac (-133399596834401031577197055955680481304665905018142338300362216214156208471656761231576771108879130312602293488592317975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-133399596834401031577197055955680481304665905018142338300362216214156208471656761231576771108879130312602293488592317975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789365765917393251599974789142131548429181448525633752053346571866454645849199291117112653052026638054768295883625420591593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH1)) = N3.frac (1789365765917393251599974789142131548429181448525633752053346571866454645849199291117112653052026638054768295883625420591593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082TAtanH0 = N3.frac (1789365765917393251599974789142131548429181448525633752053346571866454645849199291117112653052026638054768295883625420591593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19355716926112ae
  have hInt23 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (1789365765917393251599974789142131548429181448525633752053346571866454645849199291117112653052026638054768295883625420591593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789365765917393251599974789142131548429181448525633752053346571866454645849199291117112653052026638054768295883625420591593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G020082TAtanDown ^ 2)) * q11EdgeS005G020082TAtanH1)) = q11EdgeS005G020082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G020082TAtanDown ^ 2) 0 5 q11EdgeS005G020082TAtanH1 q11EdgeS005G020082TAtanH0
    q11EdgeS005G020082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G020082TAtanP0_exact : (q11EdgeS005G020082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G020082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_61d6ded3002549cb : q11EdgeS005G020082TAtanP1 = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanP1_exact : (q11EdgeS005G020082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082TAtanP1 := by
  have hBridge1 : q11EdgeS005G020082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge9 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (270397207254641977225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G020082TAtanP0 * (q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G020082TAtanP1 = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61d6ded3002549cb
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270397207254641977225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (270397207254641977225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082TAtanP0 * (q11EdgeS005G020082TAtanDown ^ 2)) = q11EdgeS005G020082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082TAtanDown ^ 2) 0 q11EdgeS005G020082TAtanP0 q11EdgeS005G020082TAtanP1 q11EdgeS005G020082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_43edfc036280e976 : q11EdgeS005G020082TAtanP2 = N3.frac (73114649691109807918037757715057418700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanP2_exact : (q11EdgeS005G020082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082TAtanP2 := by
  have hBridge1 : q11EdgeS005G020082TAtanP1 = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61d6ded3002549cb
  have hBridge2 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge9 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (270397207254641977225 : Int) * (270397207254641977225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (73114649691109807918037757715057418700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G020082TAtanP1 * (q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (73114649691109807918037757715057418700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G020082TAtanP2 = N3.frac (73114649691109807918037757715057418700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43edfc036280e976
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73114649691109807918037757715057418700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (73114649691109807918037757715057418700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082TAtanP1 * (q11EdgeS005G020082TAtanDown ^ 2)) = q11EdgeS005G020082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082TAtanDown ^ 2) 1 q11EdgeS005G020082TAtanP1 q11EdgeS005G020082TAtanP2 q11EdgeS005G020082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_416ed5e682f2b50f : q11EdgeS005G020082TAtanP3 = N3.frac (19769997085877563752801331599533323228046288406706840343265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanP3_exact : (q11EdgeS005G020082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082TAtanP3 := by
  have hBridge1 : q11EdgeS005G020082TAtanP2 = N3.frac (73114649691109807918037757715057418700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43edfc036280e976
  have hBridge2 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge9 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (73114649691109807918037757715057418700625 : Int) * (270397207254641977225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (19769997085877563752801331599533323228046288406706840343265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G020082TAtanP2 * (q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (19769997085877563752801331599533323228046288406706840343265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G020082TAtanP3 = N3.frac (19769997085877563752801331599533323228046288406706840343265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_416ed5e682f2b50f
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19769997085877563752801331599533323228046288406706840343265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (19769997085877563752801331599533323228046288406706840343265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082TAtanP2 * (q11EdgeS005G020082TAtanDown ^ 2)) = q11EdgeS005G020082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082TAtanDown ^ 2) 2 q11EdgeS005G020082TAtanP2 q11EdgeS005G020082TAtanP3 q11EdgeS005G020082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_20d17fc3f6ce6827 : q11EdgeS005G020082TAtanP4 = N3.frac (5345751999453703530402269448673975315409977765954736150320371035050931463375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanP4_exact : (q11EdgeS005G020082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082TAtanP4 := by
  have hBridge1 : q11EdgeS005G020082TAtanP3 = N3.frac (19769997085877563752801331599533323228046288406706840343265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_416ed5e682f2b50f
  have hBridge2 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge9 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (19769997085877563752801331599533323228046288406706840343265625 : Int) * (270397207254641977225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5345751999453703530402269448673975315409977765954736150320371035050931463375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G020082TAtanP3 * (q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (5345751999453703530402269448673975315409977765954736150320371035050931463375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G020082TAtanP4 = N3.frac (5345751999453703530402269448673975315409977765954736150320371035050931463375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20d17fc3f6ce6827
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5345751999453703530402269448673975315409977765954736150320371035050931463375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5345751999453703530402269448673975315409977765954736150320371035050931463375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082TAtanP3 * (q11EdgeS005G020082TAtanDown ^ 2)) = q11EdgeS005G020082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082TAtanDown ^ 2) 3 q11EdgeS005G020082TAtanP3 q11EdgeS005G020082TAtanP4 q11EdgeS005G020082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_556f0079415698b1 : q11EdgeS005G020082TAtanP5 = N3.frac (1445476411328199819322201432213469570911353776563100093284562786252235068006117383945856516156728515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanP5_exact : (q11EdgeS005G020082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082TAtanP5 := by
  have hBridge1 : q11EdgeS005G020082TAtanP4 = N3.frac (5345751999453703530402269448673975315409977765954736150320371035050931463375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20d17fc3f6ce6827
  have hBridge2 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge9 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (5345751999453703530402269448673975315409977765954736150320371035050931463375390625 : Int) * (270397207254641977225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1445476411328199819322201432213469570911353776563100093284562786252235068006117383945856516156728515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G020082TAtanP4 * (q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (1445476411328199819322201432213469570911353776563100093284562786252235068006117383945856516156728515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G020082TAtanP5 = N3.frac (1445476411328199819322201432213469570911353776563100093284562786252235068006117383945856516156728515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_556f0079415698b1
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1445476411328199819322201432213469570911353776563100093284562786252235068006117383945856516156728515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1445476411328199819322201432213469570911353776563100093284562786252235068006117383945856516156728515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082TAtanP4 * (q11EdgeS005G020082TAtanDown ^ 2)) = q11EdgeS005G020082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082TAtanDown ^ 2) 4 q11EdgeS005G020082TAtanP4 q11EdgeS005G020082TAtanP5 q11EdgeS005G020082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_79c886315ea682d9 : q11EdgeS005G020082TAtanP6 = N3.frac (390852784775607362895338090754015131792483205585803795351083906348305372357233384825666310234947140502555366581289306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanP6_exact : (q11EdgeS005G020082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082TAtanP6 := by
  have hBridge1 : q11EdgeS005G020082TAtanP5 = N3.frac (1445476411328199819322201432213469570911353776563100093284562786252235068006117383945856516156728515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_556f0079415698b1
  have hBridge2 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (16443758915 : Int) * (16443758915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (270397207254641977225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G020082TAtanDown ^ 2) = (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanDown) := pow_two q11EdgeS005G020082TAtanDown
  have hBridge9 : (q11EdgeS005G020082TAtanDown ^ 2) = N3.frac (270397207254641977225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1445476411328199819322201432213469570911353776563100093284562786252235068006117383945856516156728515625 : Int) * (270397207254641977225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (390852784775607362895338090754015131792483205585803795351083906348305372357233384825666310234947140502555366581289306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G020082TAtanP5 * (q11EdgeS005G020082TAtanDown ^ 2)) = N3.frac (390852784775607362895338090754015131792483205585803795351083906348305372357233384825666310234947140502555366581289306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G020082TAtanP6 = N3.frac (390852784775607362895338090754015131792483205585803795351083906348305372357233384825666310234947140502555366581289306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_79c886315ea682d9
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (390852784775607362895338090754015131792483205585803795351083906348305372357233384825666310234947140502555366581289306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (390852784775607362895338090754015131792483205585803795351083906348305372357233384825666310234947140502555366581289306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082TAtanP5 * (q11EdgeS005G020082TAtanDown ^ 2)) = q11EdgeS005G020082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082TAtanDown ^ 2) 5 q11EdgeS005G020082TAtanP5 q11EdgeS005G020082TAtanP6 q11EdgeS005G020082TAtanP5_exact hBridge19
def q11EdgeS005G020082TAtanSeries : QI := ⟨((462427049965436379702307757179127637749261043926949067535728364302203060153799254183744181817945079245823028370999105719089566904301204760917397869339128099985 : Rat) / (9009 * 2 ^ 520)), ((462427049993560212392113439136948698759677214875773488928735193558552794526858970055825790458193629456658564808266087661513982186178145580196162632881758014319 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G020082TAtanShifted : QI := ⟨((7056980828206154954694318102333281293380616330566322589191409420322311558822309407978682950447699205548198566048932407257572457116307309633718761380884562902772079553255382213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1411396165643913088633330036159737102837304920385180578966917004510271223430347528084306125145641000386375172188308448765788291940967366538742022383301942481714440525980564031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G020082TAtanPositive : QI := ⟨((3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401 : Rat) / (859165191650390625 * 2 ^ 520)), ((16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G020082TAtanValue : QI := ⟨((300220088947 : Rat) / 274877906944), ((600440177895 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5784af7701c2686a : q11EdgeS005G020082TAtanSeries.lo = N3.frac (462427049965436379702307757179127637749261043926949067535728364302203060153799254183744181817945079245823028370999105719089566904301204760917397869339128099985) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_c8e6c69bb11af010 : q11EdgeS005G020082TAtanSeries.hi = N3.frac (462427049993560212392113439136948698759677214875773488928735193558552794526858970055825790458193629456658564808266087661513982186178145580196162632881758014319) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G020082TAtanSeries_exact : atser q11EdgeS005G020082TAtanRatio = q11EdgeS005G020082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G020082TAtanRatio q11EdgeS005G020082TAtanDown q11EdgeS005G020082TAtanUp q11EdgeS005G020082TAtanH0 q11EdgeS005G020082TAtanP6 q11EdgeS005G020082TAtanSeries
    q11EdgeS005G020082TAtanDown_exact q11EdgeS005G020082TAtanUp_exact q11EdgeS005G020082TAtanH0_exact q11EdgeS005G020082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G020082TAtanSeries.lo = N3.frac (462427049965436379702307757179127637749261043926949067535728364302203060153799254183744181817945079245823028370999105719089566904301204760917397869339128099985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5784af7701c2686a
      have hBridge3 : q11EdgeS005G020082TAtanSeries.hi = N3.frac (462427049993560212392113439136948698759677214875773488928735193558552794526858970055825790458193629456658564808266087661513982186178145580196162632881758014319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8e6c69bb11af010
      have hBridge4 : q11EdgeS005G020082TAtanDown = N3.frac (16443758915) (1099511627776) := by simp only [q11EdgeS005G020082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G020082TAtanUp = N3.frac (4110939729) (274877906944) := by simp only [q11EdgeS005G020082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G020082TAtanH0 = N3.frac (1789365765917393251599974789142131548429181448525633752053346571866454645849199291117112653052026638054768295883625420591593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19355716926112ae
      have hBridge7 : q11EdgeS005G020082TAtanP6 = N3.frac (390852784775607362895338090754015131792483205585803795351083906348305372357233384825666310234947140502555366581289306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_79c886315ea682d9
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (16443758915 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G020082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt15 : (16443758915 : Int) * (1789365765917393251599974789142131548429181448525633752053346571866454645849199291117112653052026638054768295883625420591593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (29423899265499938434557923452731170851585106690346003616352117246713701772125938588918701497683564988330574423695723312373631967801595 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanH0) = N3.frac (29423899265499938434557923452731170851585106690346003616352117246713701772125938588918701497683564988330574423695723312373631967801595) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (16443758915 : Int) * (390852784775607362895338090754015131792483205585803795351083906348305372357233384825666310234947140502555366581289306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6427088964106469848149855941775415395457545641839338957245221539927971561841651036462676109741067786192652389502169108265946044921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanP6) = N3.frac (6427088964106469848149855941775415395457545641839338957245221539927971561841651036462676109741067786192652389502169108265946044921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (6427088964106469848149855941775415395457545641839338957245221539927971561841651036462676109741067786192652389502169108265946044921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6427088964106469848149855941775415395457545641839338957245221539927971561841651036462676109741067786192652389502169108265946044921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (6427088964106469848149855941775415395457545641839338957245221539927971561841651036462676109741067786192652389502169108265946044921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt35 : ((29423899265499938434557923452731170851585106690346003616352117246713701772125938588918701497683564988330574423695723312373631967801595 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6427088964106469848149855941775415395457545641839338957245221539927971561841651036462676109741067786192652389502169108265946044921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (462427049965436379702307757179127637749261043926949067535728364302203060153799254183744181817945079245823028370999105719089566904301204760917397869339128099985 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanH0) - ((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (462427049965436379702307757179127637749261043926949067535728364302203060153799254183744181817945079245823028370999105719089566904301204760917397869339128099985) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt40 : ((29423899265499938434557923452731170851585106690346003616352117246713701772125938588918701497683564988330574423695723312373631967801595 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6427088964106469848149855941775415395457545641839338957245221539927971561841651036462676109741067786192652389502169108265946044921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (462427049965436379702316665124431889316470579627284368261466468460462649477593996060798521986529791774159565640087206839041229920513054767301454470557389818735 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanH0) + ((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (462427049965436379702316665124431889316470579627284368261466468460462649477593996060798521986529791774159565640087206839041229920513054767301454470557389818735) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((4110939729 : Int) * 1099511627776 - (16443758915 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G020082TAtanUp - q11EdgeS005G020082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt50 : ((462427049965436379702316665124431889316470579627284368261466468460462649477593996060798521986529791774159565640087206839041229920513054767301454470557389818735 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (462427049993560212392113439136948698759677214875773488928735193558552794526858970055825790458193629456658564808266087661513982186178145580196162632881758014319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanH0) + ((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G020082TAtanUp - q11EdgeS005G020082TAtanDown)) = N3.frac (462427049993560212392113439136948698759677214875773488928735193558552794526858970055825790458193629456658564808266087661513982186178145580196162632881758014319) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt54 : (462427049965436379702307757179127637749261043926949067535728364302203060153799254183744181817945079245823028370999105719089566904301204760917397869339128099985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (462427049965436379702307757179127637749261043926949067535728364302203060153799254183744181817945079245823028370999105719089566904301204760917397869339128099985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanH0) - ((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G020082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt58 : (462427049993560212392113439136948698759677214875773488928735193558552794526858970055825790458193629456658564808266087661513982186178145580196162632881758014319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (462427049993560212392113439136948698759677214875773488928735193558552794526858970055825790458193629456658564808266087661513982186178145580196162632881758014319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanH0) + ((q11EdgeS005G020082TAtanDown * q11EdgeS005G020082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G020082TAtanUp - q11EdgeS005G020082TAtanDown)) = q11EdgeS005G020082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_4f5a3305af1fd6dd : q11EdgeS005G020082TAtanShifted.lo = N3.frac (7056980828206154954694318102333281293380616330566322589191409420322311558822309407978682950447699205548198566048932407257572457116307309633718761380884562902772079553255382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_a380e4a0e8f5fb39 : q11EdgeS005G020082TAtanShifted.hi = N3.frac (1411396165643913088633330036159737102837304920385180578966917004510271223430347528084306125145641000386375172188308448765788291940967366538742022383301942481714440525980564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G020082TAtanShifted_exact : atanS q11EdgeS005G020082TAtanReduced = q11EdgeS005G020082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G020082TAtanReduced q11EdgeS005G020082TAtanRatio q11EdgeS005G020082TAtanIndex q11EdgeS005G020082TAtanSeries q11EdgeS005G020082TAtanShifted
    q11EdgeS005G020082TAtanIndex_exact q11EdgeS005G020082TAtanRatio_exact q11EdgeS005G020082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G020082TAtanShifted.lo = N3.frac (7056980828206154954694318102333281293380616330566322589191409420322311558822309407978682950447699205548198566048932407257572457116307309633718761380884562902772079553255382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f5a3305af1fd6dd
      have hBridge3 : q11EdgeS005G020082TAtanShifted.hi = N3.frac (1411396165643913088633330036159737102837304920385180578966917004510271223430347528084306125145641000386375172188308448765788291940967366538742022383301942481714440525980564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a380e4a0e8f5fb39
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
      have hBridge22 : q11EdgeS005G020082TAtanSeries.lo = N3.frac (462427049965436379702307757179127637749261043926949067535728364302203060153799254183744181817945079245823028370999105719089566904301204760917397869339128099985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5784af7701c2686a
      have hBridge23 : q11EdgeS005G020082TAtanSeries.hi = N3.frac (462427049993560212392113439136948698759677214875773488928735193558552794526858970055825790458193629456658564808266087661513982186178145580196162632881758014319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8e6c69bb11af010
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((231823804500403058107 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (462427049965436379702307757179127637749261043926949067535728364302203060153799254183744181817945079245823028370999105719089566904301204760917397869339128099985 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7056980828206154954694318102333281293380616330566322589191409420322311558822309407978682950447699205548198566048932407257572457116307309633718761380884562902772079553255382213 : Int) * 500000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G020082TAtanSeries.lo) = N3.frac (7056980828206154954694318102333281293380616330566322589191409420322311558822309407978682950447699205548198566048932407257572457116307309633718761380884562902772079553255382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
      have hInt32 : ((92729521800161223243 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (462427049993560212392113439136948698759677214875773488928735193558552794526858970055825790458193629456658564808266087661513982186178145580196162632881758014319 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1411396165643913088633330036159737102837304920385180578966917004510271223430347528084306125145641000386375172188308448765788291940967366538742022383301942481714440525980564031 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G020082TAtanSeries.hi) = N3.frac (1411396165643913088633330036159737102837304920385180578966917004510271223430347528084306125145641000386375172188308448765788291940967366538742022383301942481714440525980564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (7056980828206154954694318102333281293380616330566322589191409420322311558822309407978682950447699205548198566048932407257572457116307309633718761380884562902772079553255382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7056980828206154954694318102333281293380616330566322589191409420322311558822309407978682950447699205548198566048932407257572457116307309633718761380884562902772079553255382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G020082TAtanSeries.lo) = q11EdgeS005G020082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
      have hInt39 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
      have hInt40 : (1411396165643913088633330036159737102837304920385180578966917004510271223430347528084306125145641000386375172188308448765788291940967366538742022383301942481714440525980564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1411396165643913088633330036159737102837304920385180578966917004510271223430347528084306125145641000386375172188308448765788291940967366538742022383301942481714440525980564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G020082TAtanSeries.hi) = q11EdgeS005G020082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G020082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_2ee81cf2642b5aac : q11EdgeS005G020082TAtanPositive.lo = N3.frac (3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9196e655c4c74af2 : q11EdgeS005G020082TAtanPositive.hi = N3.frac (16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082TAtanPositive_exact : atanP q11EdgeS005G020082TAtanMagnitude = q11EdgeS005G020082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082TAtanMagnitude q11EdgeS005G020082TAtanReduced q11EdgeS005G020082TAtanShifted q11EdgeS005G020082TAtanPositive q11EdgeS005G020082TAtanReduced_exact q11EdgeS005G020082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G020082TAtanMagnitude = N3.frac (1927394157) (1000000000) := by simp only [q11EdgeS005G020082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082TAtanShifted.lo = N3.frac (7056980828206154954694318102333281293380616330566322589191409420322311558822309407978682950447699205548198566048932407257572457116307309633718761380884562902772079553255382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f5a3305af1fd6dd
  have hBridge3 : q11EdgeS005G020082TAtanShifted.hi = N3.frac (1411396165643913088633330036159737102837304920385180578966917004510271223430347528084306125145641000386375172188308448765788291940967366538742022383301942481714440525980564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a380e4a0e8f5fb39
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (1927394157 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G020082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1411396165643913088633330036159737102837304920385180578966917004510271223430347528084306125145641000386375172188308448765788291940967366538742022383301942481714440525980564031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082TAtanShifted.hi) = N3.frac (3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7056980828206154954694318102333281293380616330566322589191409420322311558822309407978682950447699205548198566048932407257572457116307309633718761380884562902772079553255382213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082TAtanShifted.lo) = N3.frac (16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G020082TAtanPositive.lo = N3.frac (3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ee81cf2642b5aac
  have hBridge46 : q11EdgeS005G020082TAtanPositive.hi = N3.frac (16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9196e655c4c74af2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082TAtanShifted.hi) = q11EdgeS005G020082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082TAtanShifted.lo) = q11EdgeS005G020082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G020082TAtanValue_exact : atanI q11LiteralS005G020082T = q11EdgeS005G020082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G020082T q11EdgeS005G020082TAtanMagnitude q11EdgeS005G020082TAtanPositive q11EdgeS005G020082TAtanValue q11EdgeS005G020082TAtanMagnitude_exact q11EdgeS005G020082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G020082T = N3.frac (1927394157) (1000000000) := by simp only [q11LiteralS005G020082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082TAtanPositive.lo = N3.frac (3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ee81cf2642b5aac
  have hBridge3 : q11EdgeS005G020082TAtanPositive.hi = N3.frac (16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9196e655c4c74af2
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (1927394157 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G020082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt10 : (1200880355788 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1754785209702243831829638885274385254231674718223623433713045188204627395627973935699389914491597970582390040509434058932259005179259016848460533270438162874081172486331826176 rfl
  have hInt11 : (3220878430048186297361263689413342588548581642401204732610639460824252207406592802437415064394336469910960193011262170116257551150979052542678732012421046346982543420448638401 : Int) * 1099511627776 < ((1200880355788 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1194212388951390378865243712597598822000298101056573635132452005313179541552997370794948111684809084594843773221084809039944821242929133753283137234830675525918827513668173823 rfl
  have hBridge12 : (rdn q11EdgeS005G020082TAtanPositive.lo) = N3.frac (1200880355788) 1099511627776 := root129_rdn_cert (1200880355788 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((1200880355790 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8773926145789603988071044782617418722198993097750939534567550182668131296161043011050533471404666403311499119477117755458708828039339196927298216508057326205000089241839992831 rfl
  have hInt15 : (16104392150254341975352375465498458018816188548312403570602172226832310522083529674467868170681712428600836710603330863532087603686687757472690106258285085005756431941522350907 : Int) * 1099511627776 ≤ (1200880355790 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5971061847478567065403368206742501658960870998650045809659935784920903389743813521421156659477368872574669949175476584402310304071601556081420136018286865794999910758160007168 rfl
  have hBridge16 : (rup q11EdgeS005G020082TAtanPositive.hi) = N3.frac (1200880355790) 1099511627776 := root129_rup_cert (1200880355790 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G020082TAtanValue.lo = N3.frac (300220088947) (274877906944) := by simp only [q11EdgeS005G020082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G020082TAtanValue.hi = N3.frac (600440177895) (549755813888) := by simp only [q11EdgeS005G020082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1200880355788 : Int) * 274877906944 = (300220088947 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G020082TAtanPositive.lo) = q11EdgeS005G020082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1200880355790 : Int) * 549755813888 = (600440177895 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G020082TAtanPositive.hi) = q11EdgeS005G020082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G020082T : QI := ⟨((300220088947 : Rat) / 137438953472), ((600440177895 : Rat) / 274877906944)⟩
theorem q11EdgeS005G020082T_exact : smul 2 (atanI q11LiteralS005G020082T) = q11EdgeS005G020082T := by
  exact q11TFromAtan082_exact q11LiteralS005G020082T q11EdgeS005G020082TAtanValue q11EdgeS005G020082T q11EdgeS005G020082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G020082TAtanValue.lo = N3.frac (300220088947) (274877906944) := by simp only [q11EdgeS005G020082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G020082TAtanValue.hi = N3.frac (600440177895) (549755813888) := by simp only [q11EdgeS005G020082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G020082T.lo = N3.frac (300220088947) (137438953472) := by simp only [q11EdgeS005G020082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G020082T.hi = N3.frac (600440177895) (274877906944) := by simp only [q11EdgeS005G020082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (300220088947 : Int) * (137438953472 : Int) = (300220088947 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G020082TAtanValue.lo) = N3.frac (300220088947) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (300220088947 : Int) * 137438953472 = (300220088947 : Int) * 137438953472 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G020082TAtanValue.lo) = q11EdgeS005G020082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (600440177895 : Int) * (274877906944 : Int) = (600440177895 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G020082TAtanValue.hi) = N3.frac (600440177895) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (600440177895 : Int) * 274877906944 = (600440177895 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G020082TAtanValue.hi) = q11EdgeS005G020082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
