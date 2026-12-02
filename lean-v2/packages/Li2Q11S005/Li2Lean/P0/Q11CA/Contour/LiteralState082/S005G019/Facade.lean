/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G019.Edges08_08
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

def q11EdgeS005G019082PE : List EV := [q11EdgeS005G019082P00, q11EdgeS005G019082P01, q11EdgeS005G019082P02, q11EdgeS005G019082P03, q11EdgeS005G019082P04, q11EdgeS005G019082P05, q11EdgeS005G019082P06, q11EdgeS005G019082P07, q11EdgeS005G019082P08]
def q11EdgeS005G019082FE : List EV := [q11EdgeS005G019082F00, q11EdgeS005G019082F01, q11EdgeS005G019082F02, q11EdgeS005G019082F03, q11EdgeS005G019082F04]
theorem q11EdgeS005G019082PE_exact : q11PEdges q11EdgeS005G019082X q11EdgeS005G019082Y = q11EdgeS005G019082PE := by
  change [edge (q11EdgeS005G019082X - pinnedEdge 0) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X - pinnedEdge 1) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X - pinnedEdge 2) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X - pinnedEdge 3) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X - pinnedEdge 4) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X - pinnedEdge 5) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X - pinnedEdge 6) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X - pinnedEdge 7) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X - pinnedEdge 8) q11EdgeS005G019082Y] = q11EdgeS005G019082PE
  rw [q11EdgeS005G019082P00_exact, q11EdgeS005G019082P01_exact, q11EdgeS005G019082P02_exact, q11EdgeS005G019082P03_exact, q11EdgeS005G019082P04_exact, q11EdgeS005G019082P05_exact, q11EdgeS005G019082P06_exact, q11EdgeS005G019082P07_exact, q11EdgeS005G019082P08_exact]
  rfl
theorem q11EdgeS005G019082FE_exact : q11FEdges q11EdgeS005G019082X q11EdgeS005G019082Y = q11EdgeS005G019082FE := by
  change [edge (q11EdgeS005G019082X + frequencyEdge 0) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X + frequencyEdge 1) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X + frequencyEdge 2) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X + frequencyEdge 3) q11EdgeS005G019082Y, edge (q11EdgeS005G019082X + frequencyEdge 4) q11EdgeS005G019082Y] = q11EdgeS005G019082FE
  rw [q11EdgeS005G019082F00_exact, q11EdgeS005G019082F01_exact, q11EdgeS005G019082F02_exact, q11EdgeS005G019082F03_exact, q11EdgeS005G019082F04_exact]
  rfl
def q11EdgeS005G019082W : QI := ⟨((-67700624200742816679595898223220874583118063548483 : Rat) / 22549906085227463935262720000000000000000000000000), ((-33850312081015152732812381721280448362278741629201 : Rat) / 11274953042613731967631360000000000000000000000000)⟩
def q11EdgeS005G019082D : QI := ⟨((538183029179174875470105745731054556266284281 : Rat) / 184728830650183384557672202240000000000000000), ((1614549090016390998766029493043328788612115947 : Rat) / 554186491950550153673016606720000000000000000)⟩
theorem q11EdgeS005G019082WCore_exact : q11WIcore q11EdgeS005G019082X q11EdgeS005G019082PE q11EdgeS005G019082FE q11EdgeS005G019082E0 q11EdgeS005G019082E2 q11LiteralS005G019082FS48 = q11EdgeS005G019082W := by
  exact q11WICore082_exact q11EdgeS005G019082X q11EdgeS005G019082PE q11EdgeS005G019082FE q11EdgeS005G019082E0 q11EdgeS005G019082E2 q11LiteralS005G019082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G019082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G019082X = (Li2Lean.P0.Q11Data.N3.frac (149264203220588489129) (336019785482100605000)) := by unfold q11EdgeS005G019082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G019082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5669287809) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-2834643903) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G019082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1230363597) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-2460727191) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G019082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2001709395) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1000854699) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G019082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5451710831) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2725855417) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G019082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1429784665) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (5719138663) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G019082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (229110321) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (916441287) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G019082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-10450521117) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-10450521113) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G019082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14728341673) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-29456683089) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G019082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-28397717539) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-56795435073) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G019082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12155790247) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (24311580495) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G019082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (699656491317) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (349828245661) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G019082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (219684527033) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (878738108135) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G019082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (98622288333) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (3155913226663) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G019082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4819376796523) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2409688398269) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G019082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8186555) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-32746217) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G019082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-404076817089) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-404076817085) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G019082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-272498715463) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-272498715379) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G019082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0034 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((-5669287809 : Int) * (1099511627776) - (-56795435073) * (1099511627776)) * (17179869184) = (798846051) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (-5669287809) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-56795435073) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (798846051) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((-2834643903 : Int) * (549755813888) - (-28397717539) * (549755813888)) * (137438953472) = (6390768409) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (-2834643903) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-28397717539) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (6390768409) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (798846051) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (6390768409) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-8186555 : Int) * (1099511627776) - (-404076817085) * (274877906944)) * (1099511627776) = (404044070865) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-8186555) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-404076817085) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (404044070865) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-32746217 : Int) * (1099511627776) - (-404076817089) * (1099511627776)) * (137438953472) = (50505508859) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-32746217) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-404076817089) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (50505508859) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082E0.g q11EdgeS005G019082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (404044070865) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (50505508859) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((798846051 : Int) * (1099511627776) + (404044070865) * (17179869184)) * (1099511627776) = (455170218129) * (17179869184) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (798846051) (17179869184)) + (Li2Lean.P0.Q11Data.N3.frac (404044070865) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (455170218129) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((6390768409 : Int) * (137438953472) + (50505508859) * (137438953472)) * (34359738368) = (14224069317) * (137438953472) * (137438953472) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (6390768409) (137438953472)) + (Li2Lean.P0.Q11Data.N3.frac (50505508859) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (14224069317) (34359738368)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082E0.g q11EdgeS005G019082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (455170218129) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (14224069317) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (176171141290839561994240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((149264203220588489129 : Int) * (1257187716482548928405104471)) * (176171141290839561994240000000000000000000000000) = (187653122799478768137315058407251599909292795759) * (336019785482100605000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (149264203220588489129) (336019785482100605000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (187653122799478768137315058407251599909292795759) (176171141290839561994240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (22021392661354945249280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((149264203220588489129 : Int) * (157148464642155793327314923)) * (22021392661354945249280000000000000000000000000) = (23456640362150207077189604203108147630944972067) * (336019785482100605000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (149264203220588489129) (336019785482100605000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (23456640362150207077189604203108147630944972067) (22021392661354945249280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (336019785482100605000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (336019785482100605000) ≤ (149264203220588489129) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (149264203220588489129) (336019785482100605000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G019082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (187653122799478768137315058407251599909292795759) (176171141290839561994240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (23456640362150207077189604203108147630944972067) (22021392661354945249280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((12155790247 : Int) * (1099511627776) - (-32746217) * (137438953472)) * (1099511627776) = (97279068193) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (12155790247) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-32746217) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (97279068193) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((24311580495 : Int) * (274877906944) - (-8186555) * (274877906944)) * (137438953472) = (12159883525) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (24311580495) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-8186555) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (12159883525) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F00.g q11EdgeS005G019082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (97279068193) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (12159883525) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (176171141290839561994240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (176171141290839561994240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((187653122799478768137315058407251599909292795759 : Int) * (1099511627776) + (97279068193) * (176171141290839561994240000000000000000000000000)) * (176171141290839561994240000000000000000000000000) = (203239828782693383069700291697447064997183420759) * (176171141290839561994240000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (187653122799478768137315058407251599909292795759) (176171141290839561994240000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (97279068193) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (203239828782693383069700291697447064997183420759) (176171141290839561994240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (22021392661354945249280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (22021392661354945249280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((23456640362150207077189604203108147630944972067 : Int) * (137438953472) + (12159883525) * (22021392661354945249280000000000000000000000000)) * (22021392661354945249280000000000000000000000000) = (25404978610192232323395903329256371507898097067) * (22021392661354945249280000000000000000000000000) * (137438953472) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (23456640362150207077189604203108147630944972067) (22021392661354945249280000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (12159883525) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (25404978610192232323395903329256371507898097067) (22021392661354945249280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G019082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F00.g q11EdgeS005G019082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (203239828782693383069700291697447064997183420759) (176171141290839561994240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25404978610192232323395903329256371507898097067) (22021392661354945249280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (176171141290839561994240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (176171141290839561994240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((203239828782693383069700291697447064997183420759 : Int) * (2000000000000000000000) + (1693147180559945309417) * (176171141290839561994240000000000000000000000000)) * (176171141290839561994240000000000000000000000000) = (352381664368999767291414199483331800183062460759) * (176171141290839561994240000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (203239828782693383069700291697447064997183420759) (176171141290839561994240000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (352381664368999767291414199483331800183062460759) (176171141290839561994240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (22021392661354945249280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (22021392661354945249280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((25404978610192232323395903329256371507898097067 : Int) * (1000000000000000000000) + (846573590279972654709) * (22021392661354945249280000000000000000000000000)) * (22021392661354945249280000000000000000000000000) = (44047708058480530351121152498822640878757617067) * (22021392661354945249280000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (25404978610192232323395903329256371507898097067) (22021392661354945249280000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (44047708058480530351121152498822640878757617067) (22021392661354945249280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G019082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F00.g q11EdgeS005G019082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (352381664368999767291414199483331800183062460759) (176171141290839561994240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (44047708058480530351121152498822640878757617067) (22021392661354945249280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0169 : ((-5669287809 : Int) * (1099511627776) - (-2460727191) * (1099511627776)) * (549755813888) = (-1604280309) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (-5669287809) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-2460727191) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1604280309) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((-2834643903 : Int) * (549755813888) - (-1230363597) * (549755813888)) * (274877906944) = (-802140153) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (-2834643903) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-1230363597) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-802140153) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1604280309) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-802140153) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-1604280309)) * (17179869184000000000000) = (-3743320721) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1604280309) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3743320721) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-802140153)) * (8589934592000000000000) = (-1871660357) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-802140153) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-1871660357) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3743320721) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1871660357) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0220 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((-1230363597 : Int) * (549755813888) - (1000854699) * (549755813888)) * (68719476736) = (-278902287) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (-1230363597) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1000854699) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-278902287) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((-2460727191 : Int) * (1099511627776) - (2001709395) * (1099511627776)) * (549755813888) = (-2231218293) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (-2460727191) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2001709395) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2231218293) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-278902287) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-2231218293) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-278902287)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-278902287) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-2231218293)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-2231218293) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0273 : ((2001709395 : Int) * (549755813888) - (2725855417) * (1099511627776)) * (1099511627776) = (-3450001439) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (2001709395) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2725855417) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3450001439) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((1000854699 : Int) * (1099511627776) - (5451710831) * (549755813888)) * (1099511627776) = (-3450001433) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (1000854699) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (5451710831) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-3450001433) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3450001439) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-3450001433) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-3450001439)) * (16492674416640000000000) = (-14862972772214898067) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-3450001439) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-14862972772214898067) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-3450001433)) * (16492674416640000000000) = (-14862972746366260549) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-3450001433) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-14862972746366260549) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14862972772214898067) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (-14862972746366260549) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0324 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((5451710831 : Int) * (1099511627776) - (5719138663) * (1099511627776)) * (137438953472) = (-33428479) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (5451710831) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (5719138663) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-33428479) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((2725855417 : Int) * (274877906944) - (1429784665) * (549755813888)) * (549755813888) = (-133713913) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (2725855417) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1429784665) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-133713913) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-33428479) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-133713913) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-33428479)) * (51539607552000000000000) = (-6917660512880851391) * (375000000000) * (137438953472) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-33428479) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-6917660512880851391) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-133713913)) * (206158430208000000000000) = (-27670641430706001977) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-133713913) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-27670641430706001977) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6917660512880851391) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-27670641430706001977) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0377 : ((1429784665 : Int) * (1099511627776) - (916441287) * (274877906944)) * (1099511627776) = (4802697373) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (1429784665) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (916441287) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4802697373) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((5719138663 : Int) * (274877906944) - (229110321) * (1099511627776)) * (1099511627776) = (4802697379) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (5719138663) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (229110321) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (4802697379) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4802697373) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4802697379) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (4802697373)) * (8246337208320000000000) = (25056074838680660201) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (4802697373) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (25056074838680660201) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (4802697379)) * (8246337208320000000000) = (25056074869983163223) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (4802697379) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (25056074869983163223) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25056074838680660201) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (25056074869983163223) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0426 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((229110321 : Int) * (1099511627776) - (-10450521113) * (274877906944)) * (1099511627776) = (11366962397) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (229110321) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-10450521113) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11366962397) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((916441287 : Int) * (1099511627776) - (-10450521117) * (1099511627776)) * (274877906944) = (2841740601) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (916441287) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-10450521117) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2841740601) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11366962397) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2841740601) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (11366962397)) * (103079215104000000000000) = (914070888468855329807) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11366962397) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (914070888468855329807) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (2841740601)) * (8589934592000000000000) = (76172574085979853377) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2841740601) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (76172574085979853377) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (914070888468855329807) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (76172574085979853377) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0480 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((-10450521117 : Int) * (1099511627776) - (-29456683089) * (1099511627776)) * (274877906944) = (4751540493) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-10450521117) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-29456683089) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4751540493) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-10450521113 : Int) * (549755813888) - (-14728341673) * (1099511627776)) * (1099511627776) = (19006162233) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-10450521113) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-14728341673) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19006162233) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4751540493) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (19006162233) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (4751540493)) * (8589934592000000000000) = (148485640404666153169) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4751540493) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (148485640404666153169) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (19006162233)) * (34359738368000000000000) = (593942569774914612589) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19006162233) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (593942569774914612589) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (148485640404666153169) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (593942569774914612589) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0533 : ((-14728341673 : Int) * (1099511627776) - (-56795435073) * (549755813888)) * (1099511627776) = (27338751727) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-14728341673) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-56795435073) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (27338751727) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-29456683089 : Int) * (549755813888) - (-28397717539) * (1099511627776)) * (1099511627776) = (27338751989) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-29456683089) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-28397717539) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (27338751989) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P07.g q11EdgeS005G019082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (27338751727) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (27338751989) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (27338751727)) * (103079215104000000000000) = (2563007974378911248273) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (27338751727) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2563007974378911248273) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (27338751989)) * (103079215104000000000000) = (2563007998941411248011) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (27338751989) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2563007998941411248011) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P07.g q11EdgeS005G019082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2563007974378911248273) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2563007998941411248011) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0577 : ((699656491317 : Int) * (274877906944) - (24311580495) * (1099511627776)) * (1099511627776) = (602410169337) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (699656491317) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (24311580495) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (602410169337) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((349828245661 : Int) * (137438953472) - (12155790247) * (549755813888)) * (549755813888) = (301205084673) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (349828245661) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (12155790247) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (301205084673) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (602410169337) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (301205084673) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (602410169337)) * (68719476736000000000000) = (29299050070574161375189) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (602410169337) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (29299050070574161375189) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (301205084673)) * (34359738368000000000000) = (14649525035505944398781) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (301205084673) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (14649525035505944398781) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (29299050070574161375189) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14649525035505944398781) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((219684527033 : Int) * (549755813888) - (349828245661) * (137438953472)) * (549755813888) = (528909862471) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (219684527033) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (349828245661) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (528909862471) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((878738108135 : Int) * (1099511627776) - (699656491317) * (549755813888)) * (1099511627776) = (1057819724953) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (878738108135) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (699656491317) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1057819724953) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F02.g q11EdgeS005G019082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (528909862471) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1057819724953) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (528909862471)) * (164926744166400000000000) = (34489084274293889452651) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (528909862471) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (34489084274293889452651) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (1057819724953)) * (329853488332800000000000) = (68978168549305065448693) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1057819724953) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (68978168549305065448693) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F02.g q11EdgeS005G019082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (34489084274293889452651) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (68978168549305065448693) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((98622288333 : Int) * (549755813888) - (878738108135) * (34359738368)) * (549755813888) = (699218505193) * (34359738368) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (98622288333) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (878738108135) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (699218505193) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((3155913226663 : Int) * (137438953472) - (219684527033) * (1099511627776)) * (1099511627776) = (1398437010399) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (3155913226663) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (219684527033) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1398437010399) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F03.g q11EdgeS005G019082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (699218505193) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1398437010399) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (699218505193)) * (274877906944000000000000) = (1558682920808820912677) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (699218505193) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1558682920808820912677) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1398437010399)) * (549755813888000000000000) = (3117365841646621147011) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1398437010399) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3117365841646621147011) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F03.g q11EdgeS005G019082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1558682920808820912677) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3117365841646621147011) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0708 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((4819376796523 : Int) * (1099511627776) - (3155913226663) * (1099511627776)) * (274877906944) = (415865892465) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (4819376796523) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3155913226663) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (415865892465) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((2409688398269 : Int) * (34359738368) - (98622288333) * (549755813888)) * (549755813888) = (831731784941) * (549755813888) * (34359738368) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (2409688398269) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (98622288333) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (831731784941) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F04.g q11EdgeS005G019082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (415865892465) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (831731784941) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (415865892465)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (415865892465) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (831731784941)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (831731784941) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F04.g q11EdgeS005G019082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (22021392661354945249280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (11010696330677472624640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((455170218129 : Int) * (22021392661354945249280000000000000000000000000) - (44047708058480530351121152498822640878757617067) * (1099511627776)) * (11010696330677472624640000000000000000000000000) = (-17465702097073822310338692355057215443651269471) * (1099511627776) * (22021392661354945249280000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (455170218129) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (44047708058480530351121152498822640878757617067) (22021392661354945249280000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-17465702097073822310338692355057215443651269471) (11010696330677472624640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (176171141290839561994240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (176171141290839561994240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((14224069317 : Int) * (176171141290839561994240000000000000000000000000) - (352381664368999767291414199483331800183062460759) * (34359738368)) * (176171141290839561994240000000000000000000000000) = (-279451233451933280653724429204401136120562460759) * (34359738368) * (176171141290839561994240000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (14224069317) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (352381664368999767291414199483331800183062460759) (176171141290839561994240000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-279451233451933280653724429204401136120562460759) (176171141290839561994240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082E0.g q11EdgeS005G019082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G019082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F00.g q11EdgeS005G019082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17465702097073822310338692355057215443651269471) (11010696330677472624640000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-279451233451933280653724429204401136120562460759) (176171141290839561994240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (17179869184000000000000) + (-3743320721) * (1)) * (17179869184000000000000) = (-3743320721) * (1) * (17179869184000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-3743320721) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3743320721) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (8589934592000000000000) + (-1871660357) * (1)) * (8589934592000000000000) = (-1871660357) * (1) * (8589934592000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-1871660357) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1871660357) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3743320721) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1871660357) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-3743320721 : Int) * (1) + (0) * (17179869184000000000000)) * (17179869184000000000000) = (-3743320721) * (17179869184000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-3743320721) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-3743320721) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-1871660357 : Int) * (1) + (0) * (8589934592000000000000)) * (8589934592000000000000) = (-1871660357) * (8589934592000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-1871660357) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-1871660357) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3743320721) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1871660357) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-3743320721 : Int) * (16492674416640000000000) + (-14862972772214898067) * (17179869184000000000000)) * (412316860416000000000000) = (-371574319395212148979) * (17179869184000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-3743320721) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-14862972772214898067) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-371574319395212148979) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-1871660357 : Int) * (16492674416640000000000) + (-14862972746366260549) * (8589934592000000000000)) * (412316860416000000000000) = (-371574318748996210861) * (8589934592000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-1871660357) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-14862972746366260549) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-371574318748996210861) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-371574319395212148979) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-371574318748996210861) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-371574319395212148979 : Int) * (51539607552000000000000) + (-6917660512880851391) * (412316860416000000000000)) * (412316860416000000000000) = (-426915603498258960107) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-371574319395212148979) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-6917660512880851391) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-426915603498258960107) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-371574318748996210861 : Int) * (206158430208000000000000) + (-27670641430706001977) * (412316860416000000000000)) * (82463372083200000000000) = (-85383120322081642963) * (412316860416000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-371574318748996210861) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-27670641430706001977) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-85383120322081642963) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-426915603498258960107) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-85383120322081642963) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-426915603498258960107 : Int) * (8246337208320000000000) + (25056074838680660201) * (412316860416000000000000)) * (412316860416000000000000) = (825888138435774049943) * (412316860416000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-426915603498258960107) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (25056074838680660201) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (825888138435774049943) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-85383120322081642963 : Int) * (8246337208320000000000) + (25056074869983163223) * (82463372083200000000000)) * (82463372083200000000000) = (165177628377749989267) * (82463372083200000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-85383120322081642963) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (25056074869983163223) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (165177628377749989267) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (825888138435774049943) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (165177628377749989267) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((825888138435774049943 : Int) * (103079215104000000000000) + (914070888468855329807) * (412316860416000000000000)) * (412316860416000000000000) = (4482171692311195369171) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (825888138435774049943) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (914070888468855329807) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4482171692311195369171) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((165177628377749989267 : Int) * (8589934592000000000000) + (76172574085979853377) * (82463372083200000000000)) * (412316860416000000000000) = (4482171698015782908431) * (82463372083200000000000) * (8589934592000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (165177628377749989267) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (76172574085979853377) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4482171698015782908431) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4482171692311195369171) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4482171698015782908431) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((4482171692311195369171 : Int) * (8589934592000000000000) + (148485640404666153169) * (412316860416000000000000)) * (412316860416000000000000) = (11609482431735170721283) * (412316860416000000000000) * (8589934592000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (4482171692311195369171) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (148485640404666153169) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11609482431735170721283) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((4482171698015782908431 : Int) * (34359738368000000000000) + (593942569774914612589) * (412316860416000000000000)) * (412316860416000000000000) = (11609482535314758259499) * (412316860416000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (4482171698015782908431) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (593942569774914612589) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11609482535314758259499) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11609482431735170721283) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (11609482535314758259499) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (219902325555200000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((11609482431735170721283 : Int) * (103079215104000000000000) + (2563007974378911248273) * (412316860416000000000000)) * (219902325555200000000) = (11659474308933768381) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (11609482431735170721283) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2563007974378911248273) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11659474308933768381) (219902325555200000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((11609482535314758259499 : Int) * (103079215104000000000000) + (2563007998941411248011) * (412316860416000000000000)) * (137438953472000000000000) = (7287171510360134417181) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (11609482535314758259499) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2563007998941411248011) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7287171510360134417181) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P07.g q11EdgeS005G019082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11659474308933768381) (219902325555200000000)), (Li2Lean.P0.Q11Data.N3.frac (7287171510360134417181) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (219902325555200000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (109951162777600000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (11659474308933768381)) * (109951162777600000000) = (11659474308933768381) * (1) * (219902325555200000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (11659474308933768381) (219902325555200000000)) = (Li2Lean.P0.Q11Data.N3.frac (11659474308933768381) (109951162777600000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (7287171510360134417181)) * (68719476736000000000000) = (7287171510360134417181) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (7287171510360134417181) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7287171510360134417181) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P07.g q11EdgeS005G019082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11659474308933768381) (109951162777600000000)), (Li2Lean.P0.Q11Data.N3.frac (7287171510360134417181) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (11010696330677472624640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (5637476521306865983815680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-17465702097073822310338692355057215443651269471 : Int) * (68719476736000000000000) - (7287171510360134417181) * (11010696330677472624640000000000000000000000000)) * (5637476521306865983815680000000000000000000000000) = (-9540250461905529306417737755439998041159459734777) * (11010696330677472624640000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-17465702097073822310338692355057215443651269471) (11010696330677472624640000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (7287171510360134417181) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9540250461905529306417737755439998041159459734777) (5637476521306865983815680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (176171141290839561994240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (109951162777600000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (5637476521306865983815680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-279451233451933280653724429204401136120562460759 : Int) * (109951162777600000000) - (11659474308933768381) * (176171141290839561994240000000000000000000000000)) * (5637476521306865983815680000000000000000000000000) = (-9540250453146494504988753378585326484184414759913) * (176171141290839561994240000000000000000000000000) * (109951162777600000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-279451233451933280653724429204401136120562460759) (176171141290839561994240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (11659474308933768381) (109951162777600000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9540250453146494504988753378585326484184414759913) (5637476521306865983815680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082E0.g q11EdgeS005G019082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G019082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F00.g q11EdgeS005G019082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P07.g q11EdgeS005G019082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9540250461905529306417737755439998041159459734777) (5637476521306865983815680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9540250453146494504988753378585326484184414759913) (5637476521306865983815680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (68719476736000000000000) + (29299050070574161375189) * (1)) * (68719476736000000000000) = (29299050070574161375189) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (29299050070574161375189) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (29299050070574161375189) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (34359738368000000000000) + (14649525035505944398781) * (1)) * (34359738368000000000000) = (14649525035505944398781) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (14649525035505944398781) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14649525035505944398781) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (29299050070574161375189) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14649525035505944398781) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((29299050070574161375189 : Int) * (164926744166400000000000) + (34489084274293889452651) * (68719476736000000000000)) * (824633720832000000000000) = (524034022218359383765523) * (68719476736000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (29299050070574161375189) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (34489084274293889452651) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (524034022218359383765523) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((14649525035505944398781 : Int) * (329853488332800000000000) + (68978168549305065448693) * (34359738368000000000000)) * (1649267441664000000000000) = (1048068044450810658384953) * (34359738368000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (14649525035505944398781) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (68978168549305065448693) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1048068044450810658384953) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F02.g q11EdgeS005G019082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (524034022218359383765523) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1048068044450810658384953) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((524034022218359383765523 : Int) * (274877906944000000000000) + (1558682920808820912677) * (824633720832000000000000)) * (412316860416000000000000) = (264355035490392923251777) * (824633720832000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (524034022218359383765523) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1558682920808820912677) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (264355035490392923251777) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((1048068044450810658384953 : Int) * (549755813888000000000000) + (3117365841646621147011) * (1649267441664000000000000)) * (824633720832000000000000) = (528710070987875260912993) * (1649267441664000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (1048068044450810658384953) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3117365841646621147011) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (528710070987875260912993) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F02.g q11EdgeS005G019082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F03.g q11EdgeS005G019082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (264355035490392923251777) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (528710070987875260912993) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((264355035490392923251777 : Int) * (1) + (0) * (412316860416000000000000)) * (412316860416000000000000) = (264355035490392923251777) * (412316860416000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (264355035490392923251777) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (264355035490392923251777) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((528710070987875260912993 : Int) * (1) + (0) * (824633720832000000000000)) * (824633720832000000000000) = (528710070987875260912993) * (824633720832000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (528710070987875260912993) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (528710070987875260912993) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F02.g q11EdgeS005G019082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F03.g q11EdgeS005G019082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F04.g q11EdgeS005G019082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (264355035490392923251777) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (528710070987875260912993) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (5637476521306865983815680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (67649718255682391805788160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-9540250461905529306417737755439998041159459734777 : Int) * (824633720832000000000000) - (528710070987875260912993) * (5637476521306865983815680000000000000000000000000)) * (67649718255682391805788160000000000000000000000000) = (-157856307455847803794115007000141250336873721895449) * (5637476521306865983815680000000000000000000000000) * (824633720832000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-9540250461905529306417737755439998041159459734777) (5637476521306865983815680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (528710070987875260912993) (824633720832000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-157856307455847803794115007000141250336873721895449) (67649718255682391805788160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (5637476521306865983815680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (33824859127841195902894080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-9540250453146494504988753378585326484184414759913 : Int) * (412316860416000000000000) - (264355035490392923251777) * (5637476521306865983815680000000000000000000000000)) * (33824859127841195902894080000000000000000000000000) = (-78928153675078899203101101422719297534277631137603) * (5637476521306865983815680000000000000000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-9540250453146494504988753378585326484184414759913) (5637476521306865983815680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (264355035490392923251777) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-78928153675078899203101101422719297534277631137603) (33824859127841195902894080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082E0.g q11EdgeS005G019082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G019082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F00.g q11EdgeS005G019082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P07.g q11EdgeS005G019082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F02.g q11EdgeS005G019082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F03.g q11EdgeS005G019082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F04.g q11EdgeS005G019082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-157856307455847803794115007000141250336873721895449) (67649718255682391805788160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-78928153675078899203101101422719297534277631137603) (33824859127841195902894080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-272498715379) * (51539607552000000000000)) * (51539607552000000000000) = (17235390853816083314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-272498715379) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17235390853816083314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-272498715463) * (103079215104000000000000)) * (103079215104000000000000) = (34470781715591719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-272498715463) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (34470781715591719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G019082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17235390853816083314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (34470781715591719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (17235390853816083314171)) * (25769803776000000000000) = (17235390853816083314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17235390853816083314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17235390853816083314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (34470781715591719454039)) * (51539607552000000000000) = (34470781715591719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (34470781715591719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (34470781715591719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G019082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17235390853816083314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (34470781715591719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (67649718255682391805788160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (22549906085227463935262720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-157856307455847803794115007000141250336873721895449 : Int) * (51539607552000000000000) - (34470781715591719454039) * (67649718255682391805788160000000000000000000000000)) * (22549906085227463935262720000000000000000000000000) = (-67700624200742816679595898223220874583118063548483) * (67649718255682391805788160000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-157856307455847803794115007000141250336873721895449) (67649718255682391805788160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (34470781715591719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-67700624200742816679595898223220874583118063548483) (22549906085227463935262720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (33824859127841195902894080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (11274953042613731967631360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-78928153675078899203101101422719297534277631137603 : Int) * (25769803776000000000000) - (17235390853816083314171) * (33824859127841195902894080000000000000000000000000)) * (11274953042613731967631360000000000000000000000000) = (-33850312081015152732812381721280448362278741629201) * (33824859127841195902894080000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-78928153675078899203101101422719297534277631137603) (33824859127841195902894080000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17235390853816083314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-33850312081015152732812381721280448362278741629201) (11274953042613731967631360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082E0.g q11EdgeS005G019082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G019082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F00.g q11EdgeS005G019082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P07.g q11EdgeS005G019082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F02.g q11EdgeS005G019082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F03.g q11EdgeS005G019082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F04.g q11EdgeS005G019082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G019082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-67700624200742816679595898223220874583118063548483) (22549906085227463935262720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-33850312081015152732812381721280448362278741629201) (11274953042613731967631360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G019082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-67700624200742816679595898223220874583118063548483) (22549906085227463935262720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-33850312081015152732812381721280448362278741629201) (11274953042613731967631360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G019082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082E0.g q11EdgeS005G019082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G019082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F00.g q11EdgeS005G019082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P07.g q11EdgeS005G019082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F02.g q11EdgeS005G019082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F03.g q11EdgeS005G019082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F04.g q11EdgeS005G019082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G019082FS48.v))) q11EdgeS005G019082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082E0.g q11EdgeS005G019082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G019082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F00.g q11EdgeS005G019082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P00.g q11EdgeS005G019082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P01.g q11EdgeS005G019082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P02.g q11EdgeS005G019082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P03.g q11EdgeS005G019082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P04.g q11EdgeS005G019082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P05.g q11EdgeS005G019082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P06.g q11EdgeS005G019082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082P07.g q11EdgeS005G019082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F01.g q11EdgeS005G019082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F02.g q11EdgeS005G019082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F03.g q11EdgeS005G019082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G019082F04.g q11EdgeS005G019082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G019082FS48.v))) = q11EdgeS005G019082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G019082DCore_exact : q11DIcore q11EdgeS005G019082Xp q11EdgeS005G019082Yp q11EdgeS005G019082PE q11EdgeS005G019082FE q11EdgeS005G019082E0 q11EdgeS005G019082E2 q11LiteralS005G019082FS48 = q11EdgeS005G019082D := by
  refine q11DICore082_exact q11EdgeS005G019082Xp q11EdgeS005G019082Yp q11EdgeS005G019082PE q11EdgeS005G019082FE q11EdgeS005G019082E0 q11EdgeS005G019082E2 q11LiteralS005G019082FS48 q11EdgeGlobals082L11 q11EdgeS005G019082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G019082Xp = N3.frac (-72578681765325000) (67203957096420121) := by simp only [q11EdgeS005G019082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G019082Yp = N3.frac (-8233456175080207709) (13440791419284024200) := by simp only [q11EdgeS005G019082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G019082FS48.c0 = N3.frac (-1985145144279459753077674704130919039617070890782414706016315716409458467742650244860266364255387810204414750350863636116969883306696914196789796613741584349767093523533492512811641376452337083899447677618695715943197865378342820904459280698678714204827719788239662172999246144239460454161782896353256512514252123914902152765302961714258260431392167018776364589259288982434675348694538184153683727018234845456744704383197709022314616005257474282045535264452064195182690265972320109937509624614612711438917091532033770302179531299734370807673286492244023616296546682830862445648659151770807885457943362213778108917631774301401081994950809389291332822111562553444326321542136623933624236182139743140300602004505290516889506823492527683520503245929748541039076594520452194048851335988185280683240413455452103039) (5187434220762893169828799580367622162049035665826257314656211781237016823890647852703840144101717445658140411417195988203252721440020914940622110013398365968001340774409222133951537950043440304271804408432427121178005576148406598924473180691267785203797629449835802677333673691215752581935581650285792373395988146650580433208535398863268972807529902740474629939424420549617523610248869855732131759625591748388055012667872747384959020100243409921762958303967352993119170408888630067402800735637722658561623170040505176845181460355809864644851357830882086694241804746424454784752324645942059708623544159284667339827784297332473801814856642068654222587359101590150749060473388743505509945343542009447140180159084443833314053680321722356261149176592718008642449925183044243670558487616402626268759586544547896961) := by simp only [q11LiteralS005G019082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G019082FS48.c1 = N3.frac (-200736009264152405810442440618185196316060711756125079294843130861298810117009851974253479620969914499167274817968433110065466893220983760879145092605688887327668882019828571745175930080396433108780378177418234099408969164024014970961136855806998460600567123990498624425176481986868987936492279362189581120988968212021231856928710561579418665945500217633432328582200852600876359593565642489907983380906779255168997040457065199629650316194888679294065058300067675522399279796299973422759296043648404468934051206145313038357771078341646707864745013269564914681081861078412838305132816850997249465682280255820600813131983669599541249056497236254606326258795469540259852480167091529383418495867668692140136155209364737956569709245700819986479406372905499779186000375492719496260612235418393079651229586419759451311504792275152281) (348616106812651015026267216105610128794385778124703792877374821585432898789522362833823163505180066703104537327012371355619721815060343641596336695695184873151007549182715470324298298150073007619629729170867467606668519432902702883540620108325364455828155619000876031254348605677131488920577307052086625298567716603733659473002495068384378319171065673632782123394786779555937722898657939303771257895157291809268139461143994672823471549039076108022432928161599892939888979680886491083306108940582083792979236272559190174690054571487845518232301125108402975338046729572389780011559728860778502542784746962874805952161701674149865191489248935064726448542640255857220209151471649414308779558778980527306909559859763397643674154653877662253228738553427538772053071258838590003323807890826488104003332507029153306342754792275152281) := by simp only [q11LiteralS005G019082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G019082FS48.s0 = N3.frac (4792564298043961307717355388563219244577934324002115132581092571102579244909052590345212056020920641482695917338207062283902813897942856032547355303963054648672827519103589475288138291124068236674030272749933144526659416202547034207845509961029700139036113514499791381259376410474139652874707009300511777510464787799750483549431973068197378908809520277953416611712080559274022957091175451788819177133298640181063872295508661043631679122657339114034887905833080301607177697907292099004144338226223095232342187623452484669854248945367843937968210956497437452692945682109573020796514771781169768622780116776080701162876455563291844540348609284977078309085893245786962686396631913878879342151583269593730785196433560669777176279691106028656048112935377961792389810612949585451406747434588163466944050588000000000) (5187434220762893169828799580367622162049035665826257314656211781237016823890647852703840144101717445658140411417195988203252721440020914940622110013398365968001340774409222133951537950043440304271804408432427121178005576148406598924473180691267785203797629449835802677333673691215752581935581650285792373395988146650580433208535398863268972807529902740474629939424420549617523610248869855732131759625591748388055012667872747384959020100243409921762958303967352993119170408888630067402800735637722658561623170040505176845181460355809864644851357830882086694241804746424454784752324645942059708623544159284667339827784297332473801814856642068654222587359101590150749060473388743505509945343542009447140180159084443833314053680321722356261149176592718008642449925183044243670558487616402626268759586544547896961) := by simp only [q11LiteralS005G019082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G019082FS48.s1 = N3.frac (-285023235042183571383894372880944608998280750994072637458688853787147813056733450520071801036749333152674848589399334494913943302647248641756276761214859026273400570836843714207527573954273388966387664074992613950775990186275457298771046371425789351402057342300030100955111038467270635168601232243666434813641648359822144846769658941078310049157961888771461442114475803536592478609079283613345507102541692321607678153324795145559969290992472737187117589282068360528555439654239974680614554366410298945535963859878548775845956541831421858607099371019772035908662482736421526486199034301500174030501224408609679041044378780409573572339396538350683378808324791539134373432426717627544300091867526638581174382469406588455435378899181134518423110276415573543736693637617344835807577346307885091361112076775370356715187005250000000) (348616106812651015026267216105610128794385778124703792877374821585432898789522362833823163505180066703104537327012371355619721815060343641596336695695184873151007549182715470324298298150073007619629729170867467606668519432902702883540620108325364455828155619000876031254348605677131488920577307052086625298567716603733659473002495068384378319171065673632782123394786779555937722898657939303771257895157291809268139461143994672823471549039076108022432928161599892939888979680886491083306108940582083792979236272559190174690054571487845518232301125108402975338046729572389780011559728860778502542784746962874805952161701674149865191489248935064726448542640255857220209151471649414308779558778980527306909559859763397643674154653877662253228738553427538772053071258838590003323807890826488104003332507029153306342754792275152281) := by simp only [q11LiteralS005G019082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G019082FS48.v.lo = N3.frac (-272498715463) (1099511627776) := by simp only [q11LiteralS005G019082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G019082FS48.v.hi = N3.frac (-272498715379) (1099511627776) := by simp only [q11LiteralS005G019082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G019082FS48.d.lo = N3.frac (164539601741) (1099511627776) := by simp only [q11LiteralS005G019082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G019082FS48.d.hi = N3.frac (41134900655) (274877906944) := by simp only [q11LiteralS005G019082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G019082P00.g.lo = N3.frac (-5669287809) (1099511627776) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G019082P00.g.hi = N3.frac (-2834643903) (549755813888) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G019082P00.l.lo = N3.frac (-1845720569) (137438953472) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G019082P00.l.hi = N3.frac (-14765764551) (1099511627776) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G019082P00.a.lo = N3.frac (217848514229) (1099511627776) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G019082P00.a.hi = N3.frac (217848514231) (1099511627776) := by simp only [q11EdgeS005G019082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G019082PE.getD 0 dflt).g.lo = q11EdgeS005G019082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G019082PE.getD 0 dflt).g.lo = N3.frac (-5669287809) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G019082PE.getD 0 dflt).g.hi = q11EdgeS005G019082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G019082PE.getD 0 dflt).g.hi = N3.frac (-2834643903) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G019082PE.getD 0 dflt).l.lo = q11EdgeS005G019082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G019082PE.getD 0 dflt).l.lo = N3.frac (-1845720569) (137438953472) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G019082PE.getD 0 dflt).l.hi = q11EdgeS005G019082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G019082PE.getD 0 dflt).l.hi = N3.frac (-14765764551) (1099511627776) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G019082PE.getD 0 dflt).a.lo = q11EdgeS005G019082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G019082PE.getD 0 dflt).a.lo = N3.frac (217848514229) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G019082PE.getD 0 dflt).a.hi = q11EdgeS005G019082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G019082PE.getD 0 dflt).a.hi = N3.frac (217848514231) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-72578681765325000 : Int) * 1 < (0 : Int) * 67203957096420121 := by decide +kernel
  have hBridge38 : q11EdgeS005G019082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-72578681765325000 : Int) * (-14765764551 : Int) * (9236441532509169227883610112 : Int) = (133959965796093248249259375 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) = N3.frac (133959965796093248249259375) (9236441532509169227883610112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-72578681765325000 : Int) * (-1845720569 : Int) * (1154555191563646153485451264 : Int) = (16744995725645697933740625 : Int) * 67203957096420121 * 137438953472 := by decide +kernel
  have hBridge48 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) = N3.frac (16744995725645697933740625) (1154555191563646153485451264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (13440791419284024200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-8233456175080207709 : Int) * 1 < (0 : Int) * 13440791419284024200 := by decide +kernel
  have hBridge52 : q11EdgeS005G019082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-8233456175080207709 : Int) * (217848514231 : Int) * (14778306452014670764613776179200 : Int) = (-1793646194727275456660522406779 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi) = N3.frac (-1793646194727275456660522406779) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-8233456175080207709 : Int) * (217848514229 : Int) * (14778306452014670764613776179200 : Int) = (-1793646194710808544310361991361 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo) = N3.frac (-1793646194710808544310361991361) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((133959965796093248249259375 : Int) * 14778306452014670764613776179200 + (-1793646194727275456660522406779 : Int) * 9236441532509169227883610112) * (14778306452014670764613776179200 : Int) = (-1579310249453526259461707406779 : Int) * 9236441532509169227883610112 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) = N3.frac (-1579310249453526259461707406779) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((16744995725645697933740625 : Int) * 14778306452014670764613776179200 + (-1793646194710808544310361991361 : Int) * 1154555191563646153485451264) * (14778306452014670764613776179200 : Int) = (-1579310249422543610758481991361 : Int) * 1154555191563646153485451264 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) = N3.frac (-1579310249422543610758481991361) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G019082P01.g.lo = N3.frac (-1230363597) (549755813888) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G019082P01.g.hi = N3.frac (-2460727191) (1099511627776) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G019082P01.l.lo = N3.frac (-67365519923) (2199023255552) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G019082P01.l.hi = N3.frac (-67365519921) (2199023255552) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G019082P01.a.lo = N3.frac (19633525001) (274877906944) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G019082P01.a.hi = N3.frac (39267050003) (549755813888) := by simp only [q11EdgeS005G019082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G019082PE.getD 1 dflt).g.lo = q11EdgeS005G019082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G019082PE.getD 1 dflt).g.lo = N3.frac (-1230363597) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G019082PE.getD 1 dflt).g.hi = q11EdgeS005G019082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G019082PE.getD 1 dflt).g.hi = N3.frac (-2460727191) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G019082PE.getD 1 dflt).l.lo = q11EdgeS005G019082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G019082PE.getD 1 dflt).l.lo = N3.frac (-67365519923) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G019082PE.getD 1 dflt).l.hi = q11EdgeS005G019082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G019082PE.getD 1 dflt).l.hi = N3.frac (-67365519921) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G019082PE.getD 1 dflt).a.lo = q11EdgeS005G019082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G019082PE.getD 1 dflt).a.lo = N3.frac (19633525001) (274877906944) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G019082PE.getD 1 dflt).a.hi = q11EdgeS005G019082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G019082PE.getD 1 dflt).a.hi = N3.frac (39267050003) (549755813888) := hBridge89.trans hBridge78
  have hInt91 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-72578681765325000 : Int) * (-67365519921 : Int) * (18472883065018338455767220224 : Int) = (611162579037740091817415625 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) = N3.frac (611162579037740091817415625) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-72578681765325000 : Int) * (-67365519923 : Int) * (18472883065018338455767220224 : Int) = (611162579055884762258746875 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) = N3.frac (611162579055884762258746875) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-8233456175080207709 : Int) * (39267050003 : Int) * (7389153226007335382306888089600 : Int) = (-323303535324383638644929073127 : Int) * 13440791419284024200 * 549755813888 := by decide +kernel
  have hBridge105 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi) = N3.frac (-323303535324383638644929073127) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-8233456175080207709 : Int) * (19633525001 : Int) * (3694576613003667691153444044800 : Int) = (-161651767658075091234924432709 : Int) * 13440791419284024200 * 274877906944 := by decide +kernel
  have hBridge110 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo) = N3.frac (-161651767658075091234924432709) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((611162579037740091817415625 : Int) * 7389153226007335382306888089600 + (-323303535324383638644929073127 : Int) * 18472883065018338455767220224) * (7389153226007335382306888089600 : Int) = (-78838503709287601917962823127 : Int) * 18472883065018338455767220224 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) = N3.frac (-78838503709287601917962823127) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((611162579055884762258746875 : Int) * 3694576613003667691153444044800 + (-161651767658075091234924432709 : Int) * 18472883065018338455767220224) * (3694576613003667691153444044800 : Int) = (-39419251846898138783175057709 : Int) * 18472883065018338455767220224 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) = N3.frac (-39419251846898138783175057709) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G019082P02.g.lo = N3.frac (2001709395) (1099511627776) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G019082P02.g.hi = N3.frac (1000854699) (549755813888) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G019082P02.l.lo = N3.frac (-17332246275) (549755813888) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G019082P02.l.hi = N3.frac (-69328985097) (2199023255552) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G019082P02.a.lo = N3.frac (-31669317397) (549755813888) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G019082P02.a.hi = N3.frac (-7917329349) (137438953472) := by simp only [q11EdgeS005G019082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G019082PE.getD 2 dflt).g.lo = q11EdgeS005G019082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G019082PE.getD 2 dflt).g.lo = N3.frac (2001709395) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G019082PE.getD 2 dflt).g.hi = q11EdgeS005G019082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G019082PE.getD 2 dflt).g.hi = N3.frac (1000854699) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G019082PE.getD 2 dflt).l.lo = q11EdgeS005G019082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G019082PE.getD 2 dflt).l.lo = N3.frac (-17332246275) (549755813888) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G019082PE.getD 2 dflt).l.hi = q11EdgeS005G019082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G019082PE.getD 2 dflt).l.hi = N3.frac (-69328985097) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G019082PE.getD 2 dflt).a.lo = q11EdgeS005G019082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G019082PE.getD 2 dflt).a.lo = N3.frac (-31669317397) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G019082PE.getD 2 dflt).a.hi = q11EdgeS005G019082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G019082PE.getD 2 dflt).a.hi = N3.frac (-7917329349) (137438953472) := hBridge137.trans hBridge126
  have hInt139 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-72578681765325000 : Int) * (-69328985097 : Int) * (18472883065018338455767220224 : Int) = (628975793308515322045190625 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) = N3.frac (628975793308515322045190625) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-72578681765325000 : Int) * (-17332246275 : Int) * (4618220766254584613941805056 : Int) = (157243948333933081926796875 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge148 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) = N3.frac (157243948333933081926796875) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-8233456175080207709 : Int) * (-7917329349 : Int) * (1847288306501833845576722022400 : Int) = (65186984218667810923481751441 : Int) * 13440791419284024200 * 137438953472 := by decide +kernel
  have hBridge153 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi) = N3.frac (65186984218667810923481751441) (1847288306501833845576722022400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-8233456175080207709 : Int) * (-31669317397 : Int) * (7389153226007335382306888089600 : Int) = (260747936882904699869007213473 : Int) * 13440791419284024200 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo) = N3.frac (260747936882904699869007213473) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((628975793308515322045190625 : Int) * 1847288306501833845576722022400 + (65186984218667810923481751441 : Int) * 18472883065018338455767220224) * (1847288306501833845576722022400 : Int) = (128084563549519343128000813941 : Int) * 18472883065018338455767220224 * 1847288306501833845576722022400 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) = N3.frac (128084563549519343128000813941) (1847288306501833845576722022400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((157243948333933081926796875 : Int) * 7389153226007335382306888089600 + (260747936882904699869007213473 : Int) * 4618220766254584613941805056) * (7389153226007335382306888089600 : Int) = (512338254217197630951882213473 : Int) * 4618220766254584613941805056 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) = N3.frac (512338254217197630951882213473) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G019082P03.g.lo = N3.frac (5451710831) (1099511627776) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G019082P03.g.hi = N3.frac (2725855417) (549755813888) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G019082P03.l.lo = N3.frac (-8808089955) (549755813888) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G019082P03.l.hi = N3.frac (-17616179909) (1099511627776) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G019082P03.a.lo = N3.frac (-101571042441) (549755813888) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G019082P03.a.hi = N3.frac (-12696380305) (68719476736) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G019082PE.getD 3 dflt).g.lo = q11EdgeS005G019082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G019082PE.getD 3 dflt).g.lo = N3.frac (5451710831) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G019082PE.getD 3 dflt).g.hi = q11EdgeS005G019082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G019082PE.getD 3 dflt).g.hi = N3.frac (2725855417) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G019082PE.getD 3 dflt).l.lo = q11EdgeS005G019082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G019082PE.getD 3 dflt).l.lo = N3.frac (-8808089955) (549755813888) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G019082PE.getD 3 dflt).l.hi = q11EdgeS005G019082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G019082PE.getD 3 dflt).l.hi = N3.frac (-17616179909) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G019082PE.getD 3 dflt).a.lo = q11EdgeS005G019082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G019082PE.getD 3 dflt).a.lo = N3.frac (-101571042441) (549755813888) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G019082PE.getD 3 dflt).a.hi = q11EdgeS005G019082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G019082PE.getD 3 dflt).a.hi = N3.frac (-12696380305) (68719476736) := hBridge185.trans hBridge174
  have hInt187 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-72578681765325000 : Int) * (-17616179909 : Int) * (9236441532509169227883610112 : Int) = (159819889442002864731928125 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge191 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) = N3.frac (159819889442002864731928125) (9236441532509169227883610112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-72578681765325000 : Int) * (-8808089955 : Int) * (4618220766254584613941805056 : Int) = (79909944725537599976296875 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge196 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) = N3.frac (79909944725537599976296875) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (184728830650183384557672202240 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-8233456175080207709 : Int) * (-12696380305 : Int) * (184728830650183384557672202240 : Int) = (20907018164673796190371354249 : Int) * 13440791419284024200 * 68719476736 := by decide +kernel
  have hBridge201 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi) = N3.frac (20907018164673796190371354249) (184728830650183384557672202240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-8233456175080207709 : Int) * (-101571042441 : Int) * (7389153226007335382306888089600 : Int) = (836280726595185303789934377669 : Int) * 13440791419284024200 * 549755813888 := by decide +kernel
  have hBridge206 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo) = N3.frac (836280726595185303789934377669) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (184728830650183384557672202240 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (184728830650183384557672202240 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((159819889442002864731928125 : Int) * 184728830650183384557672202240 + (20907018164673796190371354249 : Int) * 9236441532509169227883610112) * (184728830650183384557672202240 : Int) = (24103415953513853485009916749 : Int) * 9236441532509169227883610112 * 184728830650183384557672202240 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) = N3.frac (24103415953513853485009916749) (184728830650183384557672202240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((79909944725537599976296875 : Int) * 7389153226007335382306888089600 + (836280726595185303789934377669 : Int) * 4618220766254584613941805056) * (7389153226007335382306888089600 : Int) = (964136638156045463752009377669 : Int) * 4618220766254584613941805056 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) = N3.frac (964136638156045463752009377669) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G019082P04.g.lo = N3.frac (1429784665) (274877906944) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G019082P04.g.hi = N3.frac (5719138663) (1099511627776) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G019082P04.l.lo = N3.frac (15868993079) (1099511627776) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G019082P04.l.hi = N3.frac (1983624135) (137438953472) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G019082P04.a.lo = N3.frac (-336633813245) (1099511627776) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G019082P04.a.hi = N3.frac (-336633813243) (1099511627776) := by simp only [q11EdgeS005G019082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G019082PE.getD 4 dflt).g.lo = q11EdgeS005G019082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G019082PE.getD 4 dflt).g.lo = N3.frac (1429784665) (274877906944) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G019082PE.getD 4 dflt).g.hi = q11EdgeS005G019082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G019082PE.getD 4 dflt).g.hi = N3.frac (5719138663) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G019082PE.getD 4 dflt).l.lo = q11EdgeS005G019082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G019082PE.getD 4 dflt).l.lo = N3.frac (15868993079) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G019082PE.getD 4 dflt).l.hi = q11EdgeS005G019082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G019082PE.getD 4 dflt).l.hi = N3.frac (1983624135) (137438953472) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G019082PE.getD 4 dflt).a.lo = q11EdgeS005G019082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G019082PE.getD 4 dflt).a.lo = N3.frac (-336633813245) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G019082PE.getD 4 dflt).a.hi = q11EdgeS005G019082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G019082PE.getD 4 dflt).a.hi = N3.frac (-336633813243) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-72578681765325000 : Int) * (1983624135 : Int) * (1154555191563646153485451264 : Int) = (-17996103104522884514859375 : Int) * 67203957096420121 * 137438953472 := by decide +kernel
  have hBridge239 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) = N3.frac (-17996103104522884514859375) (1154555191563646153485451264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-72578681765325000 : Int) * (15868993079 : Int) * (9236441532509169227883610112 : Int) = (-143968824827110740898209375 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) = N3.frac (-143968824827110740898209375) (9236441532509169227883610112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-8233456175080207709 : Int) * (-336633813243 : Int) * (14778306452014670764613776179200 : Int) = (2771659748386375752457154890287 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi) = N3.frac (2771659748386375752457154890287) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-8233456175080207709 : Int) * (-336633813245 : Int) * (2955661290402934152922755235840 : Int) = (554331949680568532961463061141 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo) = N3.frac (554331949680568532961463061141) (2955661290402934152922755235840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-17996103104522884514859375 : Int) * 14778306452014670764613776179200 + (2771659748386375752457154890287 : Int) * 1154555191563646153485451264) * (14778306452014670764613776179200 : Int) = (2541309628648482830666954890287 : Int) * 1154555191563646153485451264 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) = N3.frac (2541309628648482830666954890287) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-143968824827110740898209375 : Int) * 2955661290402934152922755235840 + (554331949680568532961463061141 : Int) * 9236441532509169227883610112) * (2955661290402934152922755235840 : Int) = (508261925735893095874036061141 : Int) * 9236441532509169227883610112 * 2955661290402934152922755235840 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) = N3.frac (508261925735893095874036061141) (2955661290402934152922755235840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G019082P05.g.lo = N3.frac (229110321) (274877906944) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G019082P05.g.hi = N3.frac (916441287) (1099511627776) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G019082P05.l.lo = N3.frac (125938598427) (2199023255552) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G019082P05.l.hi = N3.frac (125938598429) (2199023255552) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G019082P05.a.lo = N3.frac (-460649832551) (1099511627776) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G019082P05.a.hi = N3.frac (-460649832549) (1099511627776) := by simp only [q11EdgeS005G019082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G019082PE.getD 5 dflt).g.lo = q11EdgeS005G019082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G019082PE.getD 5 dflt).g.lo = N3.frac (229110321) (274877906944) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G019082PE.getD 5 dflt).g.hi = q11EdgeS005G019082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G019082PE.getD 5 dflt).g.hi = N3.frac (916441287) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G019082PE.getD 5 dflt).l.lo = q11EdgeS005G019082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G019082PE.getD 5 dflt).l.lo = N3.frac (125938598427) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G019082PE.getD 5 dflt).l.hi = q11EdgeS005G019082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G019082PE.getD 5 dflt).l.hi = N3.frac (125938598429) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G019082PE.getD 5 dflt).a.lo = q11EdgeS005G019082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G019082PE.getD 5 dflt).a.lo = N3.frac (-460649832551) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G019082PE.getD 5 dflt).a.hi = q11EdgeS005G019082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G019082PE.getD 5 dflt).a.hi = N3.frac (-460649832549) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-72578681765325000 : Int) * (125938598429 : Int) * (18472883065018338455767220224 : Int) = (-1142557182168681248959303125 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) = N3.frac (-1142557182168681248959303125) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-72578681765325000 : Int) * (125938598427 : Int) * (18472883065018338455767220224 : Int) = (-1142557182150536578517971875 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) = N3.frac (-1142557182150536578517971875) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-8233456175080207709 : Int) * (-460649832549 : Int) * (14778306452014670764613776179200 : Int) = (3792740208350227707794988920241 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi) = N3.frac (3792740208350227707794988920241) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-8233456175080207709 : Int) * (-460649832551 : Int) * (14778306452014670764613776179200 : Int) = (3792740208366694620145149335659 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo) = N3.frac (3792740208366694620145149335659) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-1142557182168681248959303125 : Int) * 14778306452014670764613776179200 + (3792740208350227707794988920241 : Int) * 18472883065018338455767220224) * (14778306452014670764613776179200 : Int) = (2878694462615282708627546420241 : Int) * 18472883065018338455767220224 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) = N3.frac (2878694462615282708627546420241) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-1142557182150536578517971875 : Int) * 14778306452014670764613776179200 + (3792740208366694620145149335659 : Int) * 18472883065018338455767220224) * (14778306452014670764613776179200 : Int) = (2878694462646265357330771835659 : Int) * 18472883065018338455767220224 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) = N3.frac (2878694462646265357330771835659) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G019082P06.g.lo = N3.frac (-10450521117) (1099511627776) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G019082P06.g.hi = N3.frac (-10450521113) (1099511627776) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G019082P06.l.lo = N3.frac (7520604329) (68719476736) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G019082P06.l.hi = N3.frac (60164834633) (549755813888) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G019082P06.a.lo = N3.frac (-573384367771) (1099511627776) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G019082P06.a.hi = N3.frac (-573384367769) (1099511627776) := by simp only [q11EdgeS005G019082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G019082PE.getD 6 dflt).g.lo = q11EdgeS005G019082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G019082PE.getD 6 dflt).g.lo = N3.frac (-10450521117) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G019082PE.getD 6 dflt).g.hi = q11EdgeS005G019082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G019082PE.getD 6 dflt).g.hi = N3.frac (-10450521113) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G019082PE.getD 6 dflt).l.lo = q11EdgeS005G019082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G019082PE.getD 6 dflt).l.lo = N3.frac (7520604329) (68719476736) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G019082PE.getD 6 dflt).l.hi = q11EdgeS005G019082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G019082PE.getD 6 dflt).l.hi = N3.frac (60164834633) (549755813888) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G019082PE.getD 6 dflt).a.lo = q11EdgeS005G019082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G019082PE.getD 6 dflt).a.lo = N3.frac (-573384367771) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G019082PE.getD 6 dflt).a.hi = q11EdgeS005G019082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G019082PE.getD 6 dflt).a.hi = N3.frac (-573384367769) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-72578681765325000 : Int) * (60164834633 : Int) * (4618220766254584613941805056 : Int) = (-545835548286488892312590625 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge335 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) = N3.frac (-545835548286488892312590625) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (577277595781823076742725632 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-72578681765325000 : Int) * (7520604329 : Int) * (577277595781823076742725632 : Int) = (-68229443534677069636490625 : Int) * 67203957096420121 * 68719476736 := by decide +kernel
  have hBridge340 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) = N3.frac (-68229443534677069636490625) (577277595781823076742725632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-8233456175080207709 : Int) * (-573384367769 : Int) * (14778306452014670764613776179200 : Int) = (4720935063502133870090164931221 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi) = N3.frac (4720935063502133870090164931221) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-8233456175080207709 : Int) * (-573384367771 : Int) * (14778306452014670764613776179200 : Int) = (4720935063518600782440325346639 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo) = N3.frac (4720935063518600782440325346639) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-545835548286488892312590625 : Int) * 14778306452014670764613776179200 + (4720935063502133870090164931221 : Int) * 4618220766254584613941805056) * (14778306452014670764613776179200 : Int) = (2974261308985369414689874931221 : Int) * 4618220766254584613941805056 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) = N3.frac (2974261308985369414689874931221) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (577277595781823076742725632 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-68229443534677069636490625 : Int) * 14778306452014670764613776179200 + (4720935063518600782440325346639 : Int) * 577277595781823076742725632) * (14778306452014670764613776179200 : Int) = (2974261309030867799746165346639 : Int) * 577277595781823076742725632 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) = N3.frac (2974261309030867799746165346639) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G019082P07.g.lo = N3.frac (-14728341673) (549755813888) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G019082P07.g.hi = N3.frac (-29456683089) (1099511627776) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G019082P07.l.lo = N3.frac (369367345551) (2199023255552) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G019082P07.l.hi = N3.frac (184683673149) (1099511627776) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G019082P07.a.lo = N3.frac (-674270054073) (1099511627776) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G019082P07.a.hi = N3.frac (-674270054071) (1099511627776) := by simp only [q11EdgeS005G019082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G019082PE.getD 7 dflt).g.lo = q11EdgeS005G019082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G019082PE.getD 7 dflt).g.lo = N3.frac (-14728341673) (549755813888) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G019082PE.getD 7 dflt).g.hi = q11EdgeS005G019082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G019082PE.getD 7 dflt).g.hi = N3.frac (-29456683089) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G019082PE.getD 7 dflt).l.lo = q11EdgeS005G019082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G019082PE.getD 7 dflt).l.lo = N3.frac (369367345551) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G019082PE.getD 7 dflt).l.hi = q11EdgeS005G019082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G019082PE.getD 7 dflt).l.hi = N3.frac (184683673149) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G019082PE.getD 7 dflt).a.lo = q11EdgeS005G019082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G019082PE.getD 7 dflt).a.lo = N3.frac (-674270054073) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G019082PE.getD 7 dflt).a.hi = q11EdgeS005G019082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G019082PE.getD 7 dflt).a.hi = N3.frac (-674270054071) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-72578681765325000 : Int) * (184683673149 : Int) * (9236441532509169227883610112 : Int) = (-1675512192591571077719803125 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) = N3.frac (-1675512192591571077719803125) (9236441532509169227883610112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-72578681765325000 : Int) * (369367345551 : Int) * (18472883065018338455767220224 : Int) = (-3351024378406107745602384375 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) = N3.frac (-3351024378406107745602384375) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-8233456175080207709 : Int) * (-674270054071 : Int) * (14778306452014670764613776179200 : Int) = (5551572940362540494709341033339 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi) = N3.frac (5551572940362540494709341033339) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-8233456175080207709 : Int) * (-674270054073 : Int) * (14778306452014670764613776179200 : Int) = (5551572940379007407059501448757 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo) = N3.frac (5551572940379007407059501448757) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-1675512192591571077719803125 : Int) * 14778306452014670764613776179200 + (5551572940362540494709341033339 : Int) * 9236441532509169227883610112) * (14778306452014670764613776179200 : Int) = (2870753432216026770357656033339 : Int) * 9236441532509169227883610112 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)) = N3.frac (2870753432216026770357656033339) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-3351024378406107745602384375 : Int) * 14778306452014670764613776179200 + (5551572940379007407059501448757 : Int) * 18472883065018338455767220224) * (14778306452014670764613776179200 : Int) = (2870753437654121210577593948757 : Int) * 18472883065018338455767220224 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)) = N3.frac (2870753437654121210577593948757) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G019082P08.g.lo = N3.frac (-28397717539) (549755813888) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G019082P08.g.hi = N3.frac (-56795435073) (1099511627776) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G019082P08.l.lo = N3.frac (506468990623) (2199023255552) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G019082P08.l.hi = N3.frac (126617247657) (549755813888) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G019082P08.a.lo = N3.frac (-381821127239) (549755813888) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G019082P08.a.hi = N3.frac (-190910563619) (274877906944) := by simp only [q11EdgeS005G019082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G019082PE.getD 8 dflt).g.lo = q11EdgeS005G019082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G019082PE.getD 8 dflt).g.lo = N3.frac (-28397717539) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G019082PE.getD 8 dflt).g.hi = q11EdgeS005G019082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G019082PE.getD 8 dflt).g.hi = N3.frac (-56795435073) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G019082PE.getD 8 dflt).l.lo = q11EdgeS005G019082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G019082PE.getD 8 dflt).l.lo = N3.frac (506468990623) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G019082PE.getD 8 dflt).l.hi = q11EdgeS005G019082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G019082PE.getD 8 dflt).l.hi = N3.frac (126617247657) (549755813888) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G019082PE.getD 8 dflt).a.lo = q11EdgeS005G019082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G019082PE.getD 8 dflt).a.lo = N3.frac (-381821127239) (549755813888) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G019082PE.getD 8 dflt).a.hi = q11EdgeS005G019082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G019082PE.getD 8 dflt).a.hi = N3.frac (-190910563619) (274877906944) := hBridge425.trans hBridge414
  have hInt427 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-72578681765325000 : Int) * (126617247657 : Int) * (4618220766254584613941805056 : Int) = (-1148714115462343185011690625 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge431 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) = N3.frac (-1148714115462343185011690625) (4618220766254584613941805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-72578681765325000 : Int) * (506468990623 : Int) * (18472883065018338455767220224 : Int) = (-4594856461804011063943434375 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) = N3.frac (-4594856461804011063943434375) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-8233456175080207709 : Int) * (-190910563619 : Int) * (3694576613003667691153444044800 : Int) = (1571853758916898396256778738871 : Int) * 13440791419284024200 * 274877906944 := by decide +kernel
  have hBridge441 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi) = N3.frac (1571853758916898396256778738871) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-8233456175080207709 : Int) * (-381821127239 : Int) * (7389153226007335382306888089600 : Int) = (3143707517842030248688637685451 : Int) * 13440791419284024200 * 549755813888 := by decide +kernel
  have hBridge446 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo) = N3.frac (3143707517842030248688637685451) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (4618220766254584613941805056 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-1148714115462343185011690625 : Int) * 3694576613003667691153444044800 + (1571853758916898396256778738871 : Int) * 4618220766254584613941805056) * (3694576613003667691153444044800 : Int) = (652882466547023848247426238871 : Int) * 4618220766254584613941805056 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi)) = N3.frac (652882466547023848247426238871) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-4594856461804011063943434375 : Int) * 7389153226007335382306888089600 + (3143707517842030248688637685451 : Int) * 18472883065018338455767220224) * (7389153226007335382306888089600 : Int) = (1305764933120425823111263935451 : Int) * 18472883065018338455767220224 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo)) = N3.frac (1305764933120425823111263935451) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G019082F00.g.lo = N3.frac (12155790247) (137438953472) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G019082F00.g.hi = N3.frac (24311580495) (274877906944) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G019082F00.l.lo = N3.frac (331419777143) (1099511627776) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G019082F00.l.hi = N3.frac (41427472143) (137438953472) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G019082F00.a.lo = N3.frac (26570076981) (34359738368) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G019082F00.a.hi = N3.frac (425121231697) (549755813888) := by simp only [q11EdgeS005G019082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G019082FE.getD 0 dflt).g.lo = q11EdgeS005G019082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G019082FE.getD 0 dflt).g.lo = N3.frac (12155790247) (137438953472) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G019082FE.getD 0 dflt).g.hi = q11EdgeS005G019082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G019082FE.getD 0 dflt).g.hi = N3.frac (24311580495) (274877906944) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G019082FE.getD 0 dflt).l.lo = q11EdgeS005G019082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G019082FE.getD 0 dflt).l.lo = N3.frac (331419777143) (1099511627776) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G019082FE.getD 0 dflt).l.hi = q11EdgeS005G019082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G019082FE.getD 0 dflt).l.hi = N3.frac (41427472143) (137438953472) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G019082FE.getD 0 dflt).a.lo = q11EdgeS005G019082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G019082FE.getD 0 dflt).a.lo = N3.frac (26570076981) (34359738368) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G019082FE.getD 0 dflt).a.hi = q11EdgeS005G019082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G019082FE.getD 0 dflt).a.hi = N3.frac (425121231697) (549755813888) := hBridge473.trans hBridge462
  have hInt475 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-72578681765325000 : Int) * (41427472143 : Int) * (1154555191563646153485451264 : Int) = (-375843914626082937605184375 : Int) * 67203957096420121 * 137438953472 := by decide +kernel
  have hBridge479 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) = N3.frac (-375843914626082937605184375) (1154555191563646153485451264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-72578681765325000 : Int) * (331419777143 : Int) * (9236441532509169227883610112 : Int) = (-3006751316999591165620809375 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge484 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) = N3.frac (-3006751316999591165620809375) (9236441532509169227883610112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-8233456175080207709 : Int) * (425121231697 : Int) * (7389153226007335382306888089600 : Int) = (-3500217030273368379016674552173 : Int) * 13440791419284024200 * 549755813888 := by decide +kernel
  have hBridge489 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi) = N3.frac (-3500217030273368379016674552173) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (461822076625458461394180505600 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-8233456175080207709 : Int) * (26570076981 : Int) * (461822076625458461394180505600 : Int) = (-218763564391570932677599646529 : Int) * 13440791419284024200 * 34359738368 := by decide +kernel
  have hBridge494 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo) = N3.frac (-218763564391570932677599646529) (461822076625458461394180505600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-375843914626082937605184375 : Int) * 7389153226007335382306888089600 + (-3500217030273368379016674552173 : Int) * 1154555191563646153485451264) * (7389153226007335382306888089600 : Int) = (-5905618083880299179689854552173 : Int) * 1154555191563646153485451264 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)) = N3.frac (-5905618083880299179689854552173) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (461822076625458461394180505600 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (461822076625458461394180505600 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-3006751316999591165620809375 : Int) * 461822076625458461394180505600 + (-218763564391570932677599646529 : Int) * 9236441532509169227883610112) * (461822076625458461394180505600 : Int) = (-369101130241550490958640115279 : Int) * 9236441532509169227883610112 * 461822076625458461394180505600 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)) = N3.frac (-369101130241550490958640115279) (461822076625458461394180505600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G019082F01.g.lo = N3.frac (699656491317) (1099511627776) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G019082F01.g.hi = N3.frac (349828245661) (549755813888) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G019082F01.l.lo = N3.frac (852619812899) (1099511627776) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G019082F01.l.hi = N3.frac (213154953225) (274877906944) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G019082F01.a.lo = N3.frac (1219473523573) (1099511627776) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G019082F01.a.hi = N3.frac (1219473523575) (1099511627776) := by simp only [q11EdgeS005G019082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G019082FE.getD 1 dflt).g.lo = q11EdgeS005G019082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G019082FE.getD 1 dflt).g.lo = N3.frac (699656491317) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G019082FE.getD 1 dflt).g.hi = q11EdgeS005G019082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G019082FE.getD 1 dflt).g.hi = N3.frac (349828245661) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G019082FE.getD 1 dflt).l.lo = q11EdgeS005G019082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G019082FE.getD 1 dflt).l.lo = N3.frac (852619812899) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G019082FE.getD 1 dflt).l.hi = q11EdgeS005G019082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G019082FE.getD 1 dflt).l.hi = N3.frac (213154953225) (274877906944) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G019082FE.getD 1 dflt).a.lo = q11EdgeS005G019082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G019082FE.getD 1 dflt).a.lo = N3.frac (1219473523573) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G019082FE.getD 1 dflt).a.hi = q11EdgeS005G019082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G019082FE.getD 1 dflt).a.hi = N3.frac (1219473523575) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-72578681765325000 : Int) * (213154953225 : Int) * (2309110383127292306970902528 : Int) = (-1933813189602501350240390625 : Int) * 67203957096420121 * 274877906944 := by decide +kernel
  have hBridge527 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) = N3.frac (-1933813189602501350240390625) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-72578681765325000 : Int) * (852619812899 : Int) * (9236441532509169227883610112 : Int) = (-7735252758400933065740896875 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge532 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) = N3.frac (-7735252758400933065740896875) (9236441532509169227883610112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (591132258080586830584551047168 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-8233456175080207709 : Int) * (1219473523575 : Int) * (591132258080586830584551047168 : Int) = (-401619272521016120125484329587 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi) = N3.frac (-401619272521016120125484329587) (591132258080586830584551047168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-8233456175080207709 : Int) * (1219473523573 : Int) * (14778306452014670764613776179200 : Int) = (-10040481813008936090786947824257 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo) = N3.frac (-10040481813008936090786947824257) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (591132258080586830584551047168 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (591132258080586830584551047168 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-1933813189602501350240390625 : Int) * 591132258080586830584551047168 + (-401619272521016120125484329587 : Int) * 2309110383127292306970902528) * (591132258080586830584551047168 : Int) = (-896675449059256465787024329587 : Int) * 2309110383127292306970902528 * 591132258080586830584551047168 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) = N3.frac (-896675449059256465787024329587) (591132258080586830584551047168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-7735252758400933065740896875 : Int) * 14778306452014670764613776179200 + (-10040481813008936090786947824257 : Int) * 9236441532509169227883610112) * (14778306452014670764613776179200 : Int) = (-22416886226450428995972382824257 : Int) * 9236441532509169227883610112 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) = N3.frac (-22416886226450428995972382824257) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G019082F02.g.lo = N3.frac (219684527033) (137438953472) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G019082F02.g.hi = N3.frac (878738108135) (549755813888) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G019082F02.l.lo = N3.frac (2487312059767) (2199023255552) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G019082F02.l.hi = N3.frac (2487312059769) (2199023255552) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G019082F02.a.lo = N3.frac (689034142457) (549755813888) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G019082F02.a.hi = N3.frac (344517071229) (274877906944) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G019082FE.getD 2 dflt).g.lo = q11EdgeS005G019082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G019082FE.getD 2 dflt).g.lo = N3.frac (219684527033) (137438953472) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G019082FE.getD 2 dflt).g.hi = q11EdgeS005G019082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G019082FE.getD 2 dflt).g.hi = N3.frac (878738108135) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G019082FE.getD 2 dflt).l.lo = q11EdgeS005G019082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G019082FE.getD 2 dflt).l.lo = N3.frac (2487312059767) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G019082FE.getD 2 dflt).l.hi = q11EdgeS005G019082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G019082FE.getD 2 dflt).l.hi = N3.frac (2487312059769) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G019082FE.getD 2 dflt).a.lo = q11EdgeS005G019082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G019082FE.getD 2 dflt).a.lo = N3.frac (689034142457) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G019082FE.getD 2 dflt).a.hi = q11EdgeS005G019082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G019082FE.getD 2 dflt).a.hi = N3.frac (344517071229) (274877906944) := hBridge569.trans hBridge558
  have hInt571 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-72578681765325000 : Int) * (2487312059769 : Int) * (18472883065018338455767220224 : Int) = (-22565728804628660853963740625 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) = N3.frac (-22565728804628660853963740625) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-72578681765325000 : Int) * (2487312059767 : Int) * (18472883065018338455767220224 : Int) = (-22565728804610516183522409375 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) = N3.frac (-22565728804610516183522409375) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-8233456175080207709 : Int) * (344517071229 : Int) * (3694576613003667691153444044800 : Int) = (-2836566207530957814069667904361 : Int) * 13440791419284024200 * 274877906944 := by decide +kernel
  have hBridge585 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi) = N3.frac (-2836566207530957814069667904361) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-8233456175080207709 : Int) * (689034142457 : Int) * (7389153226007335382306888089600 : Int) = (-5673132415053682171964255601013 : Int) * 13440791419284024200 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo) = N3.frac (-5673132415053682171964255601013) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-22565728804628660853963740625 : Int) * 3694576613003667691153444044800 + (-2836566207530957814069667904361 : Int) * 18472883065018338455767220224) * (3694576613003667691153444044800 : Int) = (-7349711968456689984862416029361 : Int) * 18472883065018338455767220224 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)) = N3.frac (-7349711968456689984862416029361) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-22565728804610516183522409375 : Int) * 7389153226007335382306888089600 + (-5673132415053682171964255601013 : Int) * 18472883065018338455767220224) * (7389153226007335382306888089600 : Int) = (-14699423936897888645373219351013 : Int) * 18472883065018338455767220224 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)) = N3.frac (-14699423936897888645373219351013) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G019082F03.g.lo = N3.frac (98622288333) (34359738368) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G019082F03.g.hi = N3.frac (3155913226663) (1099511627776) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G019082F03.l.lo = N3.frac (3081833629941) (2199023255552) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G019082F03.l.hi = N3.frac (3081833629943) (2199023255552) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G019082F03.a.lo = N3.frac (45708204971) (34359738368) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G019082F03.a.hi = N3.frac (731331279537) (549755813888) := by simp only [q11EdgeS005G019082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G019082FE.getD 3 dflt).g.lo = q11EdgeS005G019082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G019082FE.getD 3 dflt).g.lo = N3.frac (98622288333) (34359738368) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G019082FE.getD 3 dflt).g.hi = q11EdgeS005G019082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G019082FE.getD 3 dflt).g.hi = N3.frac (3155913226663) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G019082FE.getD 3 dflt).l.lo = q11EdgeS005G019082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G019082FE.getD 3 dflt).l.lo = N3.frac (3081833629941) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G019082FE.getD 3 dflt).l.hi = q11EdgeS005G019082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G019082FE.getD 3 dflt).l.hi = N3.frac (3081833629943) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G019082FE.getD 3 dflt).a.lo = q11EdgeS005G019082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G019082FE.getD 3 dflt).a.lo = N3.frac (45708204971) (34359738368) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G019082FE.getD 3 dflt).a.hi = q11EdgeS005G019082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G019082FE.getD 3 dflt).a.hi = N3.frac (731331279537) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-72578681765325000 : Int) * (3081833629943 : Int) * (18472883065018338455767220224 : Int) = (-27959427785163671002390809375 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) = N3.frac (-27959427785163671002390809375) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-72578681765325000 : Int) * (3081833629941 : Int) * (18472883065018338455767220224 : Int) = (-27959427785145526331949478125 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) = N3.frac (-27959427785145526331949478125) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-8233456175080207709 : Int) * (731331279537 : Int) * (7389153226007335382306888089600 : Int) = (-6021384039533222197426701350733 : Int) * 13440791419284024200 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi) = N3.frac (-6021384039533222197426701350733) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (461822076625458461394180505600 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-8233456175080207709 : Int) * (45708204971 : Int) * (461822076625458461394180505600 : Int) = (-376336502470311796328226321439 : Int) * 13440791419284024200 * 34359738368 := by decide +kernel
  have hBridge638 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo) = N3.frac (-376336502470311796328226321439) (461822076625458461394180505600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-27959427785163671002390809375 : Int) * 7389153226007335382306888089600 + (-6021384039533222197426701350733 : Int) * 18472883065018338455767220224) * (7389153226007335382306888089600 : Int) = (-17205155153598690598383025100733 : Int) * 18472883065018338455767220224 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)) = N3.frac (-17205155153598690598383025100733) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (461822076625458461394180505600 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (115455519156364615348545126400 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-27959427785145526331949478125 : Int) * 461822076625458461394180505600 + (-376336502470311796328226321439 : Int) * 18472883065018338455767220224) * (115455519156364615348545126400 : Int) = (-268830549274737488656740818641 : Int) * 18472883065018338455767220224 * 461822076625458461394180505600 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)) = N3.frac (-268830549274737488656740818641) (115455519156364615348545126400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G019082F04.g.lo = N3.frac (4819376796523) (1099511627776) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G019082F04.g.hi = N3.frac (2409688398269) (549755813888) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G019082F04.l.lo = N3.frac (3555822326941) (2199023255552) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G019082F04.l.hi = N3.frac (1777911163473) (1099511627776) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G019082F04.a.lo = N3.frac (1514668111371) (1099511627776) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G019082F04.a.hi = N3.frac (1514668111373) (1099511627776) := by simp only [q11EdgeS005G019082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G019082FE.getD 4 dflt).g.lo = q11EdgeS005G019082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G019082FE.getD 4 dflt).g.lo = N3.frac (4819376796523) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G019082FE.getD 4 dflt).g.hi = q11EdgeS005G019082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G019082FE.getD 4 dflt).g.hi = N3.frac (2409688398269) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G019082FE.getD 4 dflt).l.lo = q11EdgeS005G019082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G019082FE.getD 4 dflt).l.lo = N3.frac (3555822326941) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G019082FE.getD 4 dflt).l.hi = q11EdgeS005G019082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G019082FE.getD 4 dflt).l.hi = N3.frac (1777911163473) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G019082FE.getD 4 dflt).a.lo = q11EdgeS005G019082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G019082FE.getD 4 dflt).a.lo = N3.frac (1514668111371) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G019082FE.getD 4 dflt).a.hi = q11EdgeS005G019082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G019082FE.getD 4 dflt).a.hi = N3.frac (1514668111373) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-72578681765325000 : Int) * (1777911163473 : Int) * (9236441532509169227883610112 : Int) = (-16129806067590697537246715625 : Int) * 67203957096420121 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.hi) = N3.frac (-16129806067590697537246715625) (9236441532509169227883610112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-72578681765325000 : Int) * (3555822326941 : Int) * (18472883065018338455767220224 : Int) = (-32259612135136033398390103125 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.lo) = N3.frac (-32259612135136033398390103125) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-8233456175080207709 : Int) * (1514668111373 : Int) * (14778306452014670764613776179200 : Int) = (-12470953514781102637383585174457 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.hi) = N3.frac (-12470953514781102637383585174457) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-8233456175080207709 : Int) * (1514668111371 : Int) * (14778306452014670764613776179200 : Int) = (-12470953514764635725033424759039 : Int) * 13440791419284024200 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.lo) = N3.frac (-12470953514764635725033424759039) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (9236441532509169227883610112 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-16129806067590697537246715625 : Int) * 14778306452014670764613776179200 + (-12470953514781102637383585174457 : Int) * 9236441532509169227883610112) * (14778306452014670764613776179200 : Int) = (-38278643222926218696978330174457 : Int) * 9236441532509169227883610112 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.hi)) = N3.frac (-38278643222926218696978330174457) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-32259612135136033398390103125 : Int) * 14778306452014670764613776179200 + (-12470953514764635725033424759039 : Int) * 18472883065018338455767220224) * (14778306452014670764613776179200 : Int) = (-38278643222873462443745507259039 : Int) * 18472883065018338455767220224 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.lo)) = N3.frac (-38278643222873462443745507259039) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G019082E0.g.lo = N3.frac (-8186555) (274877906944) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G019082E0.g.hi = N3.frac (-32746217) (1099511627776) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G019082E0.l.lo = N3.frac (137396780729) (2199023255552) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G019082E0.l.hi = N3.frac (137396780731) (2199023255552) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G019082E0.a.lo = N3.frac (118329444437) (274877906944) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G019082E0.a.hi = N3.frac (236658888875) (549755813888) := by simp only [q11EdgeS005G019082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-72578681765325000 : Int) * (137396780731 : Int) * (18472883065018338455767220224 : Int) = (-1246509653031923377994071875 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) = N3.frac (-1246509653031923377994071875) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-72578681765325000 : Int) * (137396780729 : Int) * (18472883065018338455767220224 : Int) = (-1246509653013778707552740625 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) = N3.frac (-1246509653013778707552740625) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (295566129040293415292275523584 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-8233456175080207709 : Int) * (236658888875 : Int) * (295566129040293415292275523584 : Int) = (-77940823599819576816645973495 : Int) * 13440791419284024200 * 549755813888 := by decide +kernel
  have hBridge717 : (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi) = N3.frac (-77940823599819576816645973495) (295566129040293415292275523584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-8233456175080207709 : Int) * (118329444437 : Int) * (3694576613003667691153444044800 : Int) = (-974260294993627982120534564833 : Int) * 13440791419284024200 * 274877906944 := by decide +kernel
  have hBridge722 : (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo) = N3.frac (-974260294993627982120534564833) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (295566129040293415292275523584 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (295566129040293415292275523584 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-1246509653031923377994071875 : Int) * 295566129040293415292275523584 + (-77940823599819576816645973495 : Int) * 18472883065018338455767220224) * (295566129040293415292275523584 : Int) = (-97884978048330350864551123495 : Int) * 18472883065018338455767220224 * 295566129040293415292275523584 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)) = N3.frac (-97884978048330350864551123495) (295566129040293415292275523584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-1246509653013778707552740625 : Int) * 3694576613003667691153444044800 + (-974260294993627982120534564833 : Int) * 18472883065018338455767220224) * (3694576613003667691153444044800 : Int) = (-1223562225596383723631082689833 : Int) * 18472883065018338455767220224 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)) = N3.frac (-1223562225596383723631082689833) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G019082E2.g.lo = N3.frac (-404076817089) (1099511627776) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G019082E2.g.hi = N3.frac (-404076817085) (1099511627776) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G019082E2.l.lo = N3.frac (1331316953689) (2199023255552) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G019082E2.l.hi = N3.frac (1331316953691) (2199023255552) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G019082E2.a.lo = N3.frac (-139434011589) (137438953472) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G019082E2.a.hi = N3.frac (-557736046355) (549755813888) := by simp only [q11EdgeS005G019082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-72578681765325000 : Int) * (1331316953691 : Int) * (18472883065018338455767220224 : Int) = (-12078153688840126144320571875 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.hi) = N3.frac (-12078153688840126144320571875) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-72578681765325000 : Int) * (1331316953689 : Int) * (18472883065018338455767220224 : Int) = (-12078153688821981473879240625 : Int) * 67203957096420121 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.lo) = N3.frac (-12078153688821981473879240625) (18472883065018338455767220224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (1477830645201467076461377617920 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-8233456175080207709 : Int) * (-557736046355 : Int) * (1477830645201467076461377617920 : Int) = (918419058985279144525970470139 : Int) * 13440791419284024200 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.hi) = N3.frac (918419058985279144525970470139) (1477830645201467076461377617920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (13440791419284024200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-8233456175080207709 : Int) * (-139434011589 : Int) * (1847288306501833845576722022400 : Int) = (1148023823733657294701233139601 : Int) * 13440791419284024200 * 137438953472 := by decide +kernel
  have hBridge758 : (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.lo) = N3.frac (1148023823733657294701233139601) (1847288306501833845576722022400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (1477830645201467076461377617920 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (1477830645201467076461377617920 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-12078153688840126144320571875 : Int) * 1477830645201467076461377617920 + (918419058985279144525970470139 : Int) * 18472883065018338455767220224) * (1477830645201467076461377617920 : Int) = (-47833236121930947019675279861 : Int) * 18472883065018338455767220224 * 1477830645201467076461377617920 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.hi)) = N3.frac (-47833236121930947019675279861) (1477830645201467076461377617920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (18472883065018338455767220224 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-12078153688821981473879240625 : Int) * 1847288306501833845576722022400 + (1148023823733657294701233139601 : Int) * 18472883065018338455767220224) * (1847288306501833845576722022400 : Int) = (-59791545148540852686690922899 : Int) * 18472883065018338455767220224 * 1847288306501833845576722022400 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.lo)) = N3.frac (-59791545148540852686690922899) (1847288306501833845576722022400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-1579310249453526259461707406779 : Int) * 3694576613003667691153444044800 - (-39419251846898138783175057709 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (-1421633242065933704329007175943 : Int) * 14778306452014670764613776179200 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))) = N3.frac (-1421633242065933704329007175943) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-1579310249422543610758481991361 : Int) * 7389153226007335382306888089600 - (-78838503709287601917962823127 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (-1421633242003968406922556345107 : Int) * 14778306452014670764613776179200 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))) = N3.frac (-1421633242003968406922556345107) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-1421633242065933704329007175943 : Int) * (1385466229876375384182541516800000000000000 : Int) = (-9951432694461535930303050231601 : Int) * 93750000000 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)))) = N3.frac (-9951432694461535930303050231601) (1385466229876375384182541516800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-1421633242003968406922556345107 : Int) * (1385466229876375384182541516800000000000000 : Int) = (-9951432694027778848457894415749 : Int) * 93750000000 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)))) = N3.frac (-9951432694027778848457894415749) (1385466229876375384182541516800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 1385466229876375384182541516800000000000000 + (-9951432694461535930303050231601 : Int) * 1) * (1385466229876375384182541516800000000000000 : Int) = (-9951432694461535930303050231601 : Int) * 1 * 1385466229876375384182541516800000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) = N3.frac (-9951432694461535930303050231601) (1385466229876375384182541516800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 1385466229876375384182541516800000000000000 + (-9951432694027778848457894415749 : Int) * 1) * (1385466229876375384182541516800000000000000 : Int) = (-9951432694027778848457894415749 : Int) * 1 * 1385466229876375384182541516800000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) = N3.frac (-9951432694027778848457894415749) (1385466229876375384182541516800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (36945766130036676911534440448 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-78838503709287601917962823127 : Int) * 7389153226007335382306888089600 - (512338254217197630951882213473 : Int) * 7389153226007335382306888089600) * (36945766130036676911534440448 : Int) = (-2955883789632426164349225183 : Int) * 7389153226007335382306888089600 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))) = N3.frac (-2955883789632426164349225183) (36945766130036676911534440448) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-39419251846898138783175057709 : Int) * 1847288306501833845576722022400 - (128084563549519343128000813941 : Int) * 3694576613003667691153444044800) * (3694576613003667691153444044800 : Int) = (-295588378945936825039176685591 : Int) * 3694576613003667691153444044800 * 1847288306501833845576722022400 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))) = N3.frac (-295588378945936825039176685591) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (36945766130036676911534440448 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-2955883789632426164349225183 : Int) * (1 : Int) = (0 : Int) * 1 * 36945766130036676911534440448 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-295588378945936825039176685591 : Int) * (1 : Int) = (0 : Int) * 1 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-9951432694461535930303050231601 : Int) * 1 + (0 : Int) * 1385466229876375384182541516800000000000000) * (1385466229876375384182541516800000000000000 : Int) = (-9951432694461535930303050231601 : Int) * 1385466229876375384182541516800000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) = N3.frac (-9951432694461535930303050231601) (1385466229876375384182541516800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-9951432694027778848457894415749 : Int) * 1 + (0 : Int) * 1385466229876375384182541516800000000000000) * (1385466229876375384182541516800000000000000 : Int) = (-9951432694027778848457894415749 : Int) * 1385466229876375384182541516800000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) = N3.frac (-9951432694027778848457894415749) (1385466229876375384182541516800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (1477830645201467076461377617920 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((128084563549519343128000813941 : Int) * 7389153226007335382306888089600 - (964136638156045463752009377669 : Int) * 1847288306501833845576722022400) * (1477830645201467076461377617920 : Int) = (-90359676791593618248001224381 : Int) * 1847288306501833845576722022400 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))) = N3.frac (-90359676791593618248001224381) (1477830645201467076461377617920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (184728830650183384557672202240 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((512338254217197630951882213473 : Int) * 184728830650183384557672202240 - (24103415953513853485009916749 : Int) * 7389153226007335382306888089600) * (7389153226007335382306888089600 : Int) = (-451798383923356508448514456487 : Int) * 7389153226007335382306888089600 * 184728830650183384557672202240 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))) = N3.frac (-451798383923356508448514456487) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (1477830645201467076461377617920 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (7389153226007335382306888089600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-90359676791593618248001224381 : Int) * (7389153226007335382306888089600000000000 : Int) = (-129759696201641148203036326502480718131 : Int) * 15000000000 * 1477830645201467076461377617920 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)))) = N3.frac (-129759696201641148203036326502480718131) (7389153226007335382306888089600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (110837298390110030734603321344000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-451798383923356508448514456487 : Int) * (110837298390110030734603321344000000000000 : Int) = (-1946395442875506846795292458552541113211 : Int) * 15000000000 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)))) = N3.frac (-1946395442875506846795292458552541113211) (110837298390110030734603321344000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (7389153226007335382306888089600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-9951432694461535930303050231601 : Int) * 7389153226007335382306888089600000000000 + (-129759696201641148203036326502480718131 : Int) * 1385466229876375384182541516800000000000000) * (2770932459752750768365083033600000000000000 : Int) = (-48659886095518295965061694299036369762327 : Int) * 1385466229876375384182541516800000000000000 * 7389153226007335382306888089600000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) = N3.frac (-48659886095518295965061694299036369762327) (2770932459752750768365083033600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (110837298390110030734603321344000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-9951432694027778848457894415749 : Int) * 110837298390110030734603321344000000000000 + (-1946395442875506846795292458552541113211 : Int) * 1385466229876375384182541516800000000000000) * (2770932459752750768365083033600000000000000 : Int) = (-48659886091790536557937869160729316661773 : Int) * 1385466229876375384182541516800000000000000 * 110837298390110030734603321344000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) = N3.frac (-48659886091790536557937869160729316661773) (2770932459752750768365083033600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (184728830650183384557672202240 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((24103415953513853485009916749 : Int) * 2955661290402934152922755235840 - (508261925735893095874036061141 : Int) * 184728830650183384557672202240) * (2955661290402934152922755235840 : Int) = (-122607270479671440113877393157 : Int) * 184728830650183384557672202240 * 2955661290402934152922755235840 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))) = N3.frac (-122607270479671440113877393157) (2955661290402934152922755235840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((964136638156045463752009377669 : Int) * 14778306452014670764613776179200 - (2541309628648482830666954890287 : Int) * 7389153226007335382306888089600) * (14778306452014670764613776179200 : Int) = (-613036352336391903162936134949 : Int) * 7389153226007335382306888089600 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))) = N3.frac (-613036352336391903162936134949) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (1108372983901100307346033213440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-122607270479671440113877393157 : Int) * (1108372983901100307346033213440000000000000 : Int) = (-25372242440026218505444840942328247018053 : Int) * 375000000000 * 2955661290402934152922755235840 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)))) = N3.frac (-25372242440026218505444840942328247018053) (1108372983901100307346033213440000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-613036352336391903162936134949 : Int) * (1847288306501833845576722022400000000000000 : Int) = (-42287070729102682503700393812282136518007 : Int) * 375000000000 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)))) = N3.frac (-42287070729102682503700393812282136518007) (1847288306501833845576722022400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (1108372983901100307346033213440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (5541864919505501536730166067200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-48659886095518295965061694299036369762327 : Int) * 1108372983901100307346033213440000000000000 + (-25372242440026218505444840942328247018053 : Int) * 2770932459752750768365083033600000000000000) * (5541864919505501536730166067200000000000000 : Int) = (-224180984391167684457347593309713974614919 : Int) * 2770932459752750768365083033600000000000000 * 1108372983901100307346033213440000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) = N3.frac (-224180984391167684457347593309713974614919) (5541864919505501536730166067200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (5541864919505501536730166067200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-48659886091790536557937869160729316661773 : Int) * 1847288306501833845576722022400000000000000 + (-42287070729102682503700393812282136518007 : Int) * 2770932459752750768365083033600000000000000) * (5541864919505501536730166067200000000000000 : Int) = (-224180984370889120626976919758305042877567 : Int) * 2770932459752750768365083033600000000000000 * 1847288306501833845576722022400000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) = N3.frac (-224180984370889120626976919758305042877567) (5541864919505501536730166067200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((2541309628648482830666954890287 : Int) * 14778306452014670764613776179200 - (2878694462646265357330771835659 : Int) * 14778306452014670764613776179200) * (3694576613003667691153444044800 : Int) = (-84346208499445631665954236343 : Int) * 14778306452014670764613776179200 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))) = N3.frac (-84346208499445631665954236343) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((508261925735893095874036061141 : Int) * 14778306452014670764613776179200 - (2878694462615282708627546420241 : Int) * 2955661290402934152922755235840) * (1847288306501833845576722022400 : Int) = (-42173104241977153657170764317 : Int) * 2955661290402934152922755235840 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))) = N3.frac (-42173104241977153657170764317) (1847288306501833845576722022400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (27709324597527507683650830336000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-84346208499445631665954236343 : Int) * (27709324597527507683650830336000000000000 : Int) = (-440041241074689828424705229606743288091 : Int) * 7500000000 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)))) = N3.frac (-440041241074689828424705229606743288091) (27709324597527507683650830336000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (13854662298763753841825415168000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-42173104241977153657170764317 : Int) * (13854662298763753841825415168000000000000 : Int) = (-220020620496935145268091033667157044329 : Int) * 7500000000 * 1847288306501833845576722022400 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)))) = N3.frac (-220020620496935145268091033667157044329) (13854662298763753841825415168000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (5541864919505501536730166067200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (27709324597527507683650830336000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-224180984391167684457347593309713974614919 : Int) * 27709324597527507683650830336000000000000 + (-440041241074689828424705229606743288091 : Int) * 5541864919505501536730166067200000000000000) * (1847288306501833845576722022400000000000000 : Int) = (-104063077535368550047429546410354210744373 : Int) * 5541864919505501536730166067200000000000000 * 27709324597527507683650830336000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))))) = N3.frac (-104063077535368550047429546410354210744373) (1847288306501833845576722022400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (5541864919505501536730166067200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (13854662298763753841825415168000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-224180984370889120626976919758305042877567 : Int) * 13854662298763753841825415168000000000000 + (-220020620496935145268091033667157044329 : Int) * 5541864919505501536730166067200000000000000) * (1847288306501833845576722022400000000000000 : Int) = (-104063077523221059578071111075055953536389 : Int) * 5541864919505501536730166067200000000000000 * 13854662298763753841825415168000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))))) = N3.frac (-104063077523221059578071111075055953536389) (1847288306501833845576722022400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((2878694462615282708627546420241 : Int) * 14778306452014670764613776179200 - (2974261309030867799746165346639 : Int) * 14778306452014670764613776179200) * (7389153226007335382306888089600 : Int) = (-47783423207792545559309463199 : Int) * 14778306452014670764613776179200 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo))) = N3.frac (-47783423207792545559309463199) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((2878694462646265357330771835659 : Int) * 14778306452014670764613776179200 - (2974261308985369414689874931221 : Int) * 14778306452014670764613776179200) * (7389153226007335382306888089600 : Int) = (-47783423169552028679551547781 : Int) * 14778306452014670764613776179200 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi))) = N3.frac (-47783423169552028679551547781) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (692733114938187692091270758400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-47783423207792545559309463199 : Int) * (692733114938187692091270758400000000000000 : Int) = (-3842489715384096144518589941611413457669 : Int) * 93750000000 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)))) = N3.frac (-3842489715384096144518589941611413457669) (692733114938187692091270758400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (230911038312729230697090252800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-47783423169552028679551547781 : Int) * (230911038312729230697090252800000000000000 : Int) = (-1280829904102998797747229919246066784237 : Int) * 93750000000 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)))) = N3.frac (-1280829904102998797747229919246066784237) (230911038312729230697090252800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (692733114938187692091270758400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (5541864919505501536730166067200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-104063077535368550047429546410354210744373 : Int) * 692733114938187692091270758400000000000000 + (-3842489715384096144518589941611413457669 : Int) * 1847288306501833845576722022400000000000000) * (5541864919505501536730166067200000000000000 : Int) = (-342929150329178419298437358763953939894471 : Int) * 1847288306501833845576722022400000000000000 * 692733114938187692091270758400000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo))))) = N3.frac (-342929150329178419298437358763953939894471) (5541864919505501536730166067200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (230911038312729230697090252800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (369457661300366769115344404480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-104063077523221059578071111075055953536389 : Int) * 230911038312729230697090252800000000000000 + (-1280829904102998797747229919246066784237 : Int) * 1847288306501833845576722022400000000000000) * (369457661300366769115344404480000000000000 : Int) = (-22861943351209009992009790085804897562057 : Int) * 1847288306501833845576722022400000000000000 * 230911038312729230697090252800000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi))))) = N3.frac (-22861943351209009992009790085804897562057) (369457661300366769115344404480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (230911038312729230697090252800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((2974261308985369414689874931221 : Int) * 14778306452014670764613776179200 - (2870753437654121210577593948757 : Int) * 14778306452014670764613776179200) * (230911038312729230697090252800 : Int) = (1617310489550753189254390351 : Int) * 14778306452014670764613776179200 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo))) = N3.frac (1617310489550753189254390351) (230911038312729230697090252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (147783064520146707646137761792 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((2974261309030867799746165346639 : Int) * 14778306452014670764613776179200 - (2870753432216026770357656033339 : Int) * 14778306452014670764613776179200) * (147783064520146707646137761792 : Int) = (1035078768148410293885093133 : Int) * 14778306452014670764613776179200 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi))) = N3.frac (1035078768148410293885093133) (147783064520146707646137761792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (230911038312729230697090252800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (21647909841818365377852211200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (1617310489550753189254390351 : Int) * (21647909841818365377852211200000000000000 : Int) = (151622858393765801003048342216995609649 : Int) * 93750000000 * 230911038312729230697090252800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)))) = N3.frac (151622858393765801003048342216995609649) (21647909841818365377852211200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (147783064520146707646137761792 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (4618220766254584613941805056000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (1035078768148410293885093133 : Int) * (4618220766254584613941805056000000000000 : Int) = (32346211504292795427859690308288302289 : Int) * 93750000000 * 147783064520146707646137761792 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)))) = N3.frac (32346211504292795427859690308288302289) (4618220766254584613941805056000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (5541864919505501536730166067200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (21647909841818365377852211200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-342929150329178419298437358763953939894471 : Int) * 21647909841818365377852211200000000000000 + (151622858393765801003048342216995609649 : Int) * 5541864919505501536730166067200000000000000) * (1847288306501833845576722022400000000000000 : Int) = (-101371232860124791413885661052134354608109 : Int) * 5541864919505501536730166067200000000000000 * 21647909841818365377852211200000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo))))) = N3.frac (-101371232860124791413885661052134354608109) (1847288306501833845576722022400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (369457661300366769115344404480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (4618220766254584613941805056000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (369457661300366769115344404480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-22861943351209009992009790085804897562057 : Int) * 4618220766254584613941805056000000000000 + (32346211504292795427859690308288302289 : Int) * 369457661300366769115344404480000000000000) * (369457661300366769115344404480000000000000 : Int) = (-20274246430865586357781014861141833378937 : Int) * 369457661300366769115344404480000000000000 * 4618220766254584613941805056000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi))))) = N3.frac (-20274246430865586357781014861141833378937) (369457661300366769115344404480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((2870753432216026770357656033339 : Int) * 7389153226007335382306888089600 - (1305764933120425823111263935451 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (259223565975175124135128162437 : Int) * 14778306452014670764613776179200 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))) = N3.frac (259223565975175124135128162437) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((2870753437654121210577593948757 : Int) * 3694576613003667691153444044800 - (652882466547023848247426238871 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (259223571466025817587888993273 : Int) * 14778306452014670764613776179200 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))) = N3.frac (259223571466025817587888993273) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (461822076625458461394180505600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (259223565975175124135128162437 : Int) * (461822076625458461394180505600000000000000 : Int) = (8100736436637814773897696701444540612521 : Int) * 93750000000 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo)))) = N3.frac (8100736436637814773897696701444540612521) (461822076625458461394180505600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (259223571466025817587888993273 : Int) * (1385466229876375384182541516800000000000000 : Int) = (24302209824680696827398567301755861006727 : Int) * 93750000000 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi)))) = N3.frac (24302209824680696827398567301755861006727) (1385466229876375384182541516800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (461822076625458461394180505600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (73891532260073353823068880896000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-101371232860124791413885661052134354608109 : Int) * 461822076625458461394180505600000000000000 + (8100736436637814773897696701444540612521 : Int) * 1847288306501833845576722022400000000000000) * (73891532260073353823068880896000000000000 : Int) = (-2758731484542941292731794969854247686321 : Int) * 1847288306501833845576722022400000000000000 * 461822076625458461394180505600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))))) = N3.frac (-2758731484542941292731794969854247686321) (73891532260073353823068880896000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (369457661300366769115344404480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (1385466229876375384182541516800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (5541864919505501536730166067200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-20274246430865586357781014861141833378937 : Int) * 1385466229876375384182541516800000000000000 + (24302209824680696827398567301755861006727 : Int) * 369457661300366769115344404480000000000000) * (5541864919505501536730166067200000000000000 : Int) = (-206904857164261008057120953710104056657147 : Int) * 369457661300366769115344404480000000000000 * 1385466229876375384182541516800000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))))) = N3.frac (-206904857164261008057120953710104056657147) (5541864919505501536730166067200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (591132258080586830584551047168 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (461822076625458461394180505600 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-896675449059256465787024329587 : Int) * 461822076625458461394180505600 - (-369101130241550490958640115279 : Int) * 591132258080586830584551047168) * (14778306452014670764613776179200 : Int) = (-10605650058751795933999124550747 : Int) * 591132258080586830584551047168 * 461822076625458461394180505600 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo))) = N3.frac (-10605650058751795933999124550747) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-22416886226450428995972382824257 : Int) * 7389153226007335382306888089600 - (-5905618083880299179689854552173 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (-10605650058689830636592673719911 : Int) * 14778306452014670764613776179200 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi))) = N3.frac (-10605650058689830636592673719911) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (923644153250916922788361011200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-10605650058751795933999124550747 : Int) * (923644153250916922788361011200000000000000 : Int) = (-515820429200831071552659869248562882406959 : Int) * 187500000000 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)))) = N3.frac (-515820429200831071552659869248562882406959) (923644153250916922788361011200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-10605650058689830636592673719911 : Int) * (2770932459752750768365083033600000000000000 : Int) = (-1547461287593451911354545586317619798989601 : Int) * 187500000000 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)))) = N3.frac (-1547461287593451911354545586317619798989601) (2770932459752750768365083033600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (923644153250916922788361011200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (923644153250916922788361011200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 923644153250916922788361011200000000000000 + (-515820429200831071552659869248562882406959 : Int) * 1) * (923644153250916922788361011200000000000000 : Int) = (-515820429200831071552659869248562882406959 : Int) * 1 * 923644153250916922788361011200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo))))) = N3.frac (-515820429200831071552659869248562882406959) (923644153250916922788361011200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 2770932459752750768365083033600000000000000 + (-1547461287593451911354545586317619798989601 : Int) * 1) * (2770932459752750768365083033600000000000000 : Int) = (-1547461287593451911354545586317619798989601 : Int) * 1 * 2770932459752750768365083033600000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi))))) = N3.frac (-1547461287593451911354545586317619798989601) (2770932459752750768365083033600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-7349711968456689984862416029361 : Int) * 14778306452014670764613776179200 - (-22416886226450428995972382824257 : Int) * 3694576613003667691153444044800) * (14778306452014670764613776179200 : Int) = (-6981961647376330943477281293187 : Int) * 3694576613003667691153444044800 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo))) = N3.frac (-6981961647376330943477281293187) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (591132258080586830584551047168 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-14699423936897888645373219351013 : Int) * 591132258080586830584551047168 - (-896675449059256465787024329587 : Int) * 7389153226007335382306888089600) * (14778306452014670764613776179200 : Int) = (-6981961647314365646070830462351 : Int) * 7389153226007335382306888089600 * 591132258080586830584551047168 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi))) = N3.frac (-6981961647314365646070830462351) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (4433491935604401229384132853760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-6981961647376330943477281293187 : Int) * (4433491935604401229384132853760000000000000 : Int) = (-455278830557736404235899354248026333470647 : Int) * 300000000000 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)))) = N3.frac (-455278830557736404235899354248026333470647) (4433491935604401229384132853760000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (4433491935604401229384132853760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-6981961647314365646070830462351 : Int) * (4433491935604401229384132853760000000000000 : Int) = (-455278830553695779328002225735685013942931 : Int) * 300000000000 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)))) = N3.frac (-455278830553695779328002225735685013942931) (4433491935604401229384132853760000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (923644153250916922788361011200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (4433491935604401229384132853760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-515820429200831071552659869248562882406959 : Int) * 4433491935604401229384132853760000000000000 + (-455278830557736404235899354248026333470647 : Int) * 923644153250916922788361011200000000000000) * (22167459678022006146920664268800000000000000 : Int) = (-14656084453608627738443333633205640845120251 : Int) * 923644153250916922788361011200000000000000 * 4433491935604401229384132853760000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo))))) = N3.frac (-14656084453608627738443333633205640845120251) (22167459678022006146920664268800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (4433491935604401229384132853760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-1547461287593451911354545586317619798989601 : Int) * 4433491935604401229384132853760000000000000 + (-455278830553695779328002225735685013942931 : Int) * 2770932459752750768365083033600000000000000) * (22167459678022006146920664268800000000000000 : Int) = (-14656084453516094187476375819219383461631463 : Int) * 2770932459752750768365083033600000000000000 * 4433491935604401229384132853760000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi))))) = N3.frac (-14656084453516094187476375819219383461631463) (22167459678022006146920664268800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (184728830650183384557672202240 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-17205155153598690598383025100733 : Int) * 7389153226007335382306888089600 - (-14699423936897888645373219351013 : Int) * 7389153226007335382306888089600) * (184728830650183384557672202240 : Int) = (-62643280417520048825245143743 : Int) * 7389153226007335382306888089600 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo))) = N3.frac (-62643280417520048825245143743) (184728830650183384557672202240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (115455519156364615348545126400 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-268830549274737488656740818641 : Int) * 3694576613003667691153444044800 - (-7349711968456689984862416029361 : Int) * 115455519156364615348545126400) * (3694576613003667691153444044800 : Int) = (-1252865608334909652153290167151 : Int) * 115455519156364615348545126400 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi))) = N3.frac (-1252865608334909652153290167151) (3694576613003667691153444044800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (184728830650183384557672202240 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (92364415325091692278836101120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-62643280417520048825245143743 : Int) * (92364415325091692278836101120000000000000 : Int) = (-139643059451458673319471077108122918627 : Int) * 500000000000 * 184728830650183384557672202240 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)))) = N3.frac (-139643059451458673319471077108122918627) (92364415325091692278836101120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-1252865608334909652153290167151 : Int) * (1847288306501833845576722022400000000000000 : Int) = (-2792861188994640537829552186517240329939 : Int) * 500000000000 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)))) = N3.frac (-2792861188994640537829552186517240329939) (1847288306501833845576722022400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (92364415325091692278836101120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-14656084453608627738443333633205640845120251 : Int) * 92364415325091692278836101120000000000000 + (-139643059451458673319471077108122918627 : Int) * 22167459678022006146920664268800000000000000) * (22167459678022006146920664268800000000000000 : Int) = (-14689598787876977820040006691711590345590731 : Int) * 22167459678022006146920664268800000000000000 * 92364415325091692278836101120000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo))))) = N3.frac (-14689598787876977820040006691711590345590731) (22167459678022006146920664268800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (1847288306501833845576722022400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-14656084453516094187476375819219383461631463 : Int) * 1847288306501833845576722022400000000000000 + (-2792861188994640537829552186517240329939 : Int) * 22167459678022006146920664268800000000000000) * (22167459678022006146920664268800000000000000 : Int) = (-14689598787784029873930330445457590345590731 : Int) * 22167459678022006146920664268800000000000000 * 1847288306501833845576722022400000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi))))) = N3.frac (-14689598787784029873930330445457590345590731) (22167459678022006146920664268800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (115455519156364615348545126400 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-38278643222926218696978330174457 : Int) * 115455519156364615348545126400 - (-268830549274737488656740818641 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (-3868332915759820148915505388409 : Int) * 14778306452014670764613776179200 * 115455519156364615348545126400 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo))) = N3.frac (-3868332915759820148915505388409) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-38278643222873462443745507259039 : Int) * 7389153226007335382306888089600 - (-17205155153598690598383025100733 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (-3868332915676081246979457057573 : Int) * 14778306452014670764613776179200 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi))) = N3.frac (-3868332915676081246979457057573) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-3868332915759820148915505388409 : Int) * (1 : Int) = (0 : Int) * 1 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-3868332915676081246979457057573 : Int) * (1 : Int) = (0 : Int) * 1 * 14778306452014670764613776179200 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-14689598787876977820040006691711590345590731 : Int) * 1 + (0 : Int) * 22167459678022006146920664268800000000000000) * (22167459678022006146920664268800000000000000 : Int) = (-14689598787876977820040006691711590345590731 : Int) * 22167459678022006146920664268800000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo))))) = N3.frac (-14689598787876977820040006691711590345590731) (22167459678022006146920664268800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-14689598787784029873930330445457590345590731 : Int) * 1 + (0 : Int) * 22167459678022006146920664268800000000000000) * (22167459678022006146920664268800000000000000 : Int) = (-14689598787784029873930330445457590345590731 : Int) * 22167459678022006146920664268800000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi))))) = N3.frac (-14689598787784029873930330445457590345590731) (22167459678022006146920664268800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-1579310249453526259461707406779 : Int) * 7389153226007335382306888089600 - (1305764933120425823111263935451 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (-4190840115694377905684235277681 : Int) * 14778306452014670764613776179200 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))) = N3.frac (-4190840115694377905684235277681) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-1579310249422543610758481991361 : Int) * 3694576613003667691153444044800 - (652882466547023848247426238871 : Int) * 14778306452014670764613776179200) * (2955661290402934152922755235840 : Int) = (-838168023122127800749637389369 : Int) * 14778306452014670764613776179200 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))) = N3.frac (-838168023122127800749637389369) (2955661290402934152922755235840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (295566129040293415292275523584 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (1847288306501833845576722022400 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-97884978048330350864551123495 : Int) * 1847288306501833845576722022400 - (-59791545148540852686690922899 : Int) * 295566129040293415292275523584) * (7389153226007335382306888089600 : Int) = (-2207958270614095360867014395779 : Int) * 295566129040293415292275523584 * 1847288306501833845576722022400 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.lo))) = N3.frac (-2207958270614095360867014395779) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (1477830645201467076461377617920 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-1223562225596383723631082689833 : Int) * 1477830645201467076461377617920 - (-47833236121930947019675279861 : Int) * 3694576613003667691153444044800) * (7389153226007335382306888089600 : Int) = (-2207958270583112712163788980361 : Int) * 3694576613003667691153444044800 * 1477830645201467076461377617920 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.hi))) = N3.frac (-2207958270583112712163788980361) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-4190840115694377905684235277681 : Int) * 7389153226007335382306888089600 + (-2207958270614095360867014395779 : Int) * 14778306452014670764613776179200) * (14778306452014670764613776179200 : Int) = (-8606756656922568627418264069239 : Int) * 14778306452014670764613776179200 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.lo)))) = N3.frac (-8606756656922568627418264069239) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (2955661290402934152922755235840 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-838168023122127800749637389369 : Int) * 7389153226007335382306888089600 + (-2207958270583112712163788980361 : Int) * 2955661290402934152922755235840) * (14778306452014670764613776179200 : Int) = (-8606756656776864428075764907567 : Int) * 2955661290402934152922755235840 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.hi)))) = N3.frac (-8606756656776864428075764907567) (14778306452014670764613776179200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (176171141290839561994240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-72578681765325000 : Int) * (157148464642155793327314923 : Int) * (176171141290839561994240000000000000000 : Int) = (-456225136206898127138520036447354257799 : Int) * 67203957096420121 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G019082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-456225136206898127138520036447354257799) (176171141290839561994240000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (1409369130326716495953920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-72578681765325000 : Int) * (1257187716482548928405104471 : Int) * (1409369130326716495953920000000000000000 : Int) = (-3649801087754501994344506992160773210723 : Int) * 67203957096420121 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G019082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-3649801087754501994344506992160773210723) (1409369130326716495953920000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (3694576613003667691153444044800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-5905618083880299179689854552173 : Int) * 3694576613003667691153444044800 - (-1223562225596383723631082689833 : Int) * 7389153226007335382306888089600) * (7389153226007335382306888089600 : Int) = (-3458493632687531732427689172507 : Int) * 7389153226007335382306888089600 * 3694576613003667691153444044800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo))) = N3.frac (-3458493632687531732427689172507) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (461822076625458461394180505600 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (295566129040293415292275523584 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-369101130241550490958640115279 : Int) * 295566129040293415292275523584 - (-97884978048330350864551123495 : Int) * 461822076625458461394180505600) * (7389153226007335382306888089600 : Int) = (-3458493632656549083724463757089 : Int) * 461822076625458461394180505600 * 295566129040293415292275523584 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi))) = N3.frac (-3458493632656549083724463757089) (7389153226007335382306888089600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (176171141290839561994240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (45099812170454927870525440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-456225136206898127138520036447354257799 : Int) * 7389153226007335382306888089600 + (-3458493632687531732427689172507 : Int) * 176171141290839561994240000000000000000) * (45099812170454927870525440000000000000000 : Int) = (-137902604795037281219016849377562484918419 : Int) * 176171141290839561994240000000000000000 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)))) = N3.frac (-137902604795037281219016849377562484918419) (45099812170454927870525440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (1409369130326716495953920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (7389153226007335382306888089600 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (45099812170454927870525440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-3649801087754501994344506992160773210723 : Int) * 7389153226007335382306888089600 + (-3458493632656549083724463757089 : Int) * 1409369130326716495953920000000000000000) * (45099812170454927870525440000000000000000 : Int) = (-137902604734026321410115921485283658758761 : Int) * 1409369130326716495953920000000000000000 * 7389153226007335382306888089600 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)))) = N3.frac (-137902604734026321410115921485283658758761) (45099812170454927870525440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (45099812170454927870525440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (45099812170454927870525440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-137902604795037281219016849377562484918419 : Int) * 1 + (0 : Int) * 45099812170454927870525440000000000000000) * (45099812170454927870525440000000000000000 : Int) = (-137902604795037281219016849377562484918419 : Int) * 45099812170454927870525440000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)))) + (0 : Rat)) = N3.frac (-137902604795037281219016849377562484918419) (45099812170454927870525440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (45099812170454927870525440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (45099812170454927870525440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-137902604734026321410115921485283658758761 : Int) * 1 + (0 : Int) * 45099812170454927870525440000000000000000) * (45099812170454927870525440000000000000000 : Int) = (-137902604734026321410115921485283658758761 : Int) * 45099812170454927870525440000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)))) + (0 : Rat)) = N3.frac (-137902604734026321410115921485283658758761) (45099812170454927870525440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (45099812170454927870525440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (90199624340909855741050880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-8606756656922568627418264069239 : Int) * 45099812170454927870525440000000000000000 - (-137902604734026321410115921485283658758761 : Int) * 14778306452014670764613776179200) * (90199624340909855741050880000000000000000 : Int) = (223273735731952980787649664813590999158147 : Int) * 14778306452014670764613776179200 * 45099812170454927870525440000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.lo)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)))) + (0 : Rat))) = N3.frac (223273735731952980787649664813590999158147) (90199624340909855741050880000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (14778306452014670764613776179200 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (45099812170454927870525440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (90199624340909855741050880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-8606756656776864428075764907567 : Int) * 45099812170454927870525440000000000000000 - (-137902604795037281219016849377562484918419 : Int) * 14778306452014670764613776179200) * (90199624340909855741050880000000000000000 : Int) = (223273735854864208262766578957963104602463 : Int) * 14778306452014670764613776179200 * 45099812170454927870525440000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.hi)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)))) + (0 : Rat))) = N3.frac (223273735854864208262766578957963104602463) (90199624340909855741050880000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (73891532260073353823068880896000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (36945766130036676911534440448000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-2758731484542941292731794969854247686321 : Int) * (36945766130036676911534440448000000000000 : Int) = (-2758731484542941292731794969854247686321 : Int) * 1 * 73891532260073353823068880896000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo)))))) = N3.frac (-2758731484542941292731794969854247686321) (36945766130036676911534440448000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (5541864919505501536730166067200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-206904857164261008057120953710104056657147 : Int) * (2770932459752750768365083033600000000000000 : Int) = (-206904857164261008057120953710104056657147 : Int) * 1 * 5541864919505501536730166067200000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi)))))) = N3.frac (-206904857164261008057120953710104056657147) (2770932459752750768365083033600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (90199624340909855741050880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (2770932459752750768365083033600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (69273311493818769209127075840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((223273735731952980787649664813590999158147 : Int) * 2770932459752750768365083033600000000000000 - (-206904857164261008057120953710104056657147 : Int) * 90199624340909855741050880000000000000000) * (69273311493818769209127075840000000000000000 : Int) = (176646850471246414446342966419590488769885571 : Int) * 90199624340909855741050880000000000000000 * 2770932459752750768365083033600000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.lo)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))))))) = N3.frac (176646850471246414446342966419590488769885571) (69273311493818769209127075840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (90199624340909855741050880000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (36945766130036676911534440448000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (23091103831272923069709025280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((223273735854864208262766578957963104602463 : Int) * 36945766130036676911534440448000000000000 - (-2758731484542941292731794969854247686321 : Int) * 90199624340909855741050880000000000000000) * (23091103831272923069709025280000000000000000 : Int) = (58882283556684575623225616069397459582181153 : Int) * 90199624340909855741050880000000000000000 * 36945766130036676911534440448000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.hi)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))))))) = N3.frac (58882283556684575623225616069397459582181153) (23091103831272923069709025280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (69273311493818769209127075840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (184728830650183384557672202240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((176646850471246414446342966419590488769885571 : Int) * 22167459678022006146920664268800000000000000 - (-14689598787784029873930330445457590345590731 : Int) * 69273311493818769209127075840000000000000000) * (184728830650183384557672202240000000000000000 : Int) = (593471591154857354139667330831054556266284281 : Int) * 69273311493818769209127075840000000000000000 * 22167459678022006146920664268800000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.lo)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)))))) = N3.frac (593471591154857354139667330831054556266284281) (184728830650183384557672202240000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (23091103831272923069709025280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (22167459678022006146920664268800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (554186491950550153673016606720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((58882283556684575623225616069397459582181153 : Int) * 22167459678022006146920664268800000000000000 - (-14689598787876977820040006691711590345590731 : Int) * 23091103831272923069709025280000000000000000) * (554186491950550153673016606720000000000000000 : Int) = (1780414775057354260458414952958328788612115947 : Int) * 23091103831272923069709025280000000000000000 * 22167459678022006146920664268800000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.hi)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)))))) = N3.frac (1780414775057354260458414952958328788612115947) (554186491950550153673016606720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (164539601741 : Int) * (549755813888 : Int) = (164539601741 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G019082FS48.d.lo) = N3.frac (164539601741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (41134900655 : Int) * (137438953472 : Int) = (41134900655 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G019082FS48.d.hi) = N3.frac (41134900655) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (184728830650183384557672202240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (184728830650183384557672202240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((593471591154857354139667330831054556266284281 : Int) * 137438953472 - (41134900655 : Int) * 184728830650183384557672202240000000000000000) * (184728830650183384557672202240000000000000000 : Int) = (538183029179174875470105745731054556266284281 : Int) * 184728830650183384557672202240000000000000000 * 137438953472 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.lo)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G019082FS48.d.hi)) = N3.frac (538183029179174875470105745731054556266284281) (184728830650183384557672202240000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (554186491950550153673016606720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (554186491950550153673016606720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((1780414775057354260458414952958328788612115947 : Int) * 549755813888 - (164539601741 : Int) * 554186491950550153673016606720000000000000000) * (554186491950550153673016606720000000000000000 : Int) = (1614549090016390998766029493043328788612115947 : Int) * 554186491950550153673016606720000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.hi)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G019082FS48.d.lo)) = N3.frac (1614549090016390998766029493043328788612115947) (554186491950550153673016606720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G019082D.lo = N3.frac (538183029179174875470105745731054556266284281) (184728830650183384557672202240000000000000000) := by simp only [q11EdgeS005G019082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G019082D.hi = N3.frac (1614549090016390998766029493043328788612115947) (554186491950550153673016606720000000000000000) := by simp only [q11EdgeS005G019082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (184728830650183384557672202240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (184728830650183384557672202240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (538183029179174875470105745731054556266284281 : Int) * 184728830650183384557672202240000000000000000 = (538183029179174875470105745731054556266284281 : Int) * 184728830650183384557672202240000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.lo)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G019082FS48.d.hi)) = q11EdgeS005G019082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (554186491950550153673016606720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (554186491950550153673016606720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (1614549090016390998766029493043328788612115947 : Int) * 554186491950550153673016606720000000000000000 = (1614549090016390998766029493043328788612115947 : Int) * 554186491950550153673016606720000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E2.l.hi) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E2.a.hi)))) - (((q11EdgeS005G019082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * q11EdgeS005G019082E0.l.lo) + (q11EdgeS005G019082Yp * q11EdgeS005G019082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 0 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 5 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 6 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 7 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082PE.getD 8 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 0 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 1 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 2 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 4 dflt).l.hi) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G019082Xp * (q11EdgeS005G019082FE.getD 3 dflt).l.lo) + (q11EdgeS005G019082Yp * (q11EdgeS005G019082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G019082FS48.d.lo)) = q11EdgeS005G019082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G019082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G019082C q11LiteralS005G019082S = q11EdgeS005G019082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G019082C q11LiteralS005G019082S q11EdgeS005G019082X q11EdgeS005G019082Y q11EdgeS005G019082PE q11EdgeS005G019082FE q11EdgeS005G019082E0 q11EdgeS005G019082E2 q11LiteralS005G019082FS48 q11EdgeS005G019082W
    q11EdgeS005G019082X_exact q11EdgeS005G019082Y_exact q11EdgeS005G019082PE_exact q11EdgeS005G019082FE_exact q11EdgeS005G019082E0_exact q11EdgeS005G019082E2_exact q11LiteralS005G019082FS48_exact q11EdgeS005G019082WCore_exact
theorem q11EdgeS005G019082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G019082C q11LiteralS005G019082S = (q11EdgeS005G019082W, q11EdgeS005G019082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G019082C q11LiteralS005G019082S q11EdgeS005G019082X q11EdgeS005G019082Y q11EdgeS005G019082Xp q11EdgeS005G019082Yp q11EdgeS005G019082PE q11EdgeS005G019082FE q11EdgeS005G019082E0 q11EdgeS005G019082E2 q11LiteralS005G019082FS48 q11EdgeS005G019082W q11EdgeS005G019082D
    q11EdgeS005G019082X_exact q11EdgeS005G019082Y_exact q11EdgeS005G019082Xp_exact q11EdgeS005G019082Yp_exact q11EdgeS005G019082PE_exact q11EdgeS005G019082FE_exact q11EdgeS005G019082E0_exact q11EdgeS005G019082E2_exact q11LiteralS005G019082FS48_exact q11EdgeS005G019082WCore_exact q11EdgeS005G019082DCore_exact
def q11EdgeS005G019082TAtanMagnitude : Rat := ((227110011 : Rat) / 125000000)
def q11EdgeS005G019082TAtanReduced : Rat := ((125000000 : Rat) / 227110011)
def q11EdgeS005G019082TAtanRatio : Rat := ((22889989 : Rat) / 579220022)
def q11EdgeS005G019082TAtanDown : Rat := ((43451206983 : Rat) / 1099511627776)
def q11EdgeS005G019082TAtanUp : Rat := ((5431400873 : Rat) / 137438953472)
def q11EdgeS005G019082TAtanIndex : Nat := 2
theorem q11EdgeS005G019082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G019082T = q11EdgeS005G019082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G019082T = N3.frac (227110011) (125000000) := by simp only [q11LiteralS005G019082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (125000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 125000000 ≤ (227110011 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G019082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082TAtanMagnitude = N3.frac (227110011) (125000000) := by simp only [q11EdgeS005G019082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227110011 : Int) * 125000000 = (227110011 : Int) * 125000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G019082T = q11EdgeS005G019082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G019082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082TAtanMagnitude = q11EdgeS005G019082TAtanReduced := by
  have hBridge1 : q11EdgeS005G019082TAtanMagnitude = N3.frac (227110011) (125000000) := by simp only [q11EdgeS005G019082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G019082TAtanReduced = N3.frac (125000000) (227110011) := by simp only [q11EdgeS005G019082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (125000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 125000000 < (227110011 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G019082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 125000000 * (227110011 : Int) = (125000000 : Int) * 1 * (227110011 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G019082TAtanMagnitude) = N3.frac (125000000) (227110011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G019082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G019082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G019082TAtanMagnitude) = N3.frac (125000000) (227110011) := hBridge14.trans hBridge13
  have hInt16 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125000000 : Int) * 227110011 = (125000000 : Int) * 227110011 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G019082TAtanMagnitude) = q11EdgeS005G019082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G019082TAtanIndex_exact : atIdx q11EdgeS005G019082TAtanReduced = q11EdgeS005G019082TAtanIndex := by
  have hBridge1 : q11EdgeS005G019082TAtanReduced = N3.frac (125000000) (227110011) := by simp only [q11EdgeS005G019082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (227110011 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 227110011 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (227110011 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 227110011 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (227110011 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (125000000 : Int) * 8 < (5 : Int) * 227110011 := by decide +kernel
  have hBridge37 : q11EdgeS005G019082TAtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge25] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_pos hBridge37, q11EdgeS005G019082TAtanIndex]
theorem q11EdgeS005G019082TAtanRatio_exact : (q11EdgeS005G019082TAtanReduced - (q11EdgeS005G019082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082TAtanReduced * ((q11EdgeS005G019082TAtanIndex : Rat) / 4)) = q11EdgeS005G019082TAtanRatio := by
  have hBridge1 : q11EdgeS005G019082TAtanReduced = N3.frac (125000000) (227110011) := by simp only [q11EdgeS005G019082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G019082TAtanRatio = N3.frac (22889989) (579220022) := by simp only [q11EdgeS005G019082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge5 : (q11EdgeS005G019082TAtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G019082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G019082TAtanIndex : Rat) = N3.frac (2) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G019082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (454220022 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((125000000 : Int) * 2 - (1 : Int) * 227110011) * (454220022 : Int) = (22889989 : Int) * 227110011 * 2 := by decide +kernel
  have hBridge18 : (q11EdgeS005G019082TAtanReduced - ((q11EdgeS005G019082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (22889989) (454220022) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125000000 : Int) * (1 : Int) * (227110011 : Int) = (62500000 : Int) * 227110011 * 2 := by decide +kernel
  have hBridge23 : (q11EdgeS005G019082TAtanReduced * ((q11EdgeS005G019082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (62500000) (227110011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 227110011 + (62500000 : Int) * 1) * (227110011 : Int) = (289610011 : Int) * 1 * 227110011 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G019082TAtanReduced * ((q11EdgeS005G019082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (289610011) (227110011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (454220022 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (227110011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (579220022 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (289610011 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (22889989 : Int) * 227110011 * (579220022 : Int) = (22889989 : Int) * 454220022 * (289610011 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G019082TAtanReduced - ((q11EdgeS005G019082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082TAtanReduced * ((q11EdgeS005G019082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (22889989) (579220022) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (579220022 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (579220022 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (22889989 : Int) * 579220022 = (22889989 : Int) * 579220022 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082TAtanReduced - ((q11EdgeS005G019082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082TAtanReduced * ((q11EdgeS005G019082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082TAtanDown_exact : rdn q11EdgeS005G019082TAtanRatio = q11EdgeS005G019082TAtanDown := by
  have hBridge1 : q11EdgeS005G019082TAtanRatio = N3.frac (22889989) (579220022) := by simp only [q11EdgeS005G019082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (579220022 : Nat) := by decide +kernel
  have hInt3 : (43451206983 : Int) * 579220022 ≤ (22889989 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (22889989 : Int) * 1099511627776 < ((43451206983 : Int)+1) * 579220022 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G019082TAtanRatio * (1099511627776 : Rat)⌋ = (43451206983 : Int) := N3.floor_mul (43451206983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G019082TAtanRatio) = N3.frac (43451206983) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (43451206983 : Int) * 1099511627776 = (43451206983 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G019082TAtanRatio) = q11EdgeS005G019082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G019082TAtanUp_exact : rup q11EdgeS005G019082TAtanRatio = q11EdgeS005G019082TAtanUp := by
  have hBridge1 : q11EdgeS005G019082TAtanRatio = N3.frac (22889989) (579220022) := by simp only [q11EdgeS005G019082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G019082TAtanRatio) = N3.frac (-22889989) (579220022) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (22889989) (579220022))
  have hInt3 : 0 < (579220022 : Nat) := by decide +kernel
  have hInt4 : (-43451206984 : Int) * 579220022 ≤ (-22889989 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-22889989 : Int) * 1099511627776 < ((-43451206984 : Int)+1) * 579220022 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G019082TAtanRatio) * (1099511627776 : Rat)⌋ = (-43451206984 : Int) := N3.floor_mul (-43451206984 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G019082TAtanRatio) = N3.frac (43451206984) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082TAtanUp = N3.frac (5431400873) (137438953472) := by simp only [q11EdgeS005G019082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (43451206984 : Int) * 137438953472 = (5431400873 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G019082TAtanRatio) = q11EdgeS005G019082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G019082TAtanH0 : Rat := ((993649150029104720265098770519514300618125096269439365849872021516200576947189172703439686912722633534943233015469920539277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G019082TAtanH1 : Rat := ((821585292883197460363930699355224600584938174595553957201592085374670825871999885038428075781958441 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G019082TAtanH2 : Rat := ((135895645170884542032252675247051132227711056125359784999264236840541795757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G019082TAtanH3 : Rat := ((16057015241786863983167422348845155040456038413991 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G019082TAtanH4 : Rat := ((13281191949266405350107335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G019082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082TAtanP1 : Rat := ((1888007388279507962289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G019082TAtanP2 : Rat := ((3564571898198008739691039483246949046119521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G019082TAtanP3 : Rat := ((6729938079851350615123209555638397508927806660278227597454743569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G019082TAtanP4 : Rat := ((12706172817422955182161360549775066562902516591486684764364575727474627309868217269441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G019082TAtanP5 : Rat := ((23989348156050790977403306765325562099011179660815660192583815202521215627060222382424769820214573580110449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G019082TAtanP6 : Rat := ((45292066558633284088320320400245708386692410478193445038520413271676126827728797414151712900363282963806177910114939099546857761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G019082TAtanH6_exact : hsum (-q11EdgeS005G019082TAtanDown ^ 2) 6 0 = q11EdgeS005G019082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G019082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G019082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G019082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G019082TAtanH5_exact : hsum (-q11EdgeS005G019082TAtanDown ^ 2) 5 1 = q11EdgeS005G019082TAtanH5 := by
  have hBridge1 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (-1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-1888007388279507962289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH6)) = q11EdgeS005G019082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G019082TAtanDown ^ 2) 5 0 q11EdgeS005G019082TAtanH6 q11EdgeS005G019082TAtanH5
    q11EdgeS005G019082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_4f154bbc21ed1a55 : q11EdgeS005G019082TAtanH4 = N3.frac (13281191949266405350107335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanH4_exact : hsum (-q11EdgeS005G019082TAtanDown ^ 2) 4 2 = q11EdgeS005G019082TAtanH4 := by
  have hBridge1 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (-1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-1888007388279507962289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1888007388279507962289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH5) = N3.frac (-1888007388279507962289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1888007388279507962289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281191949266405350107335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH5)) = N3.frac (13281191949266405350107335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082TAtanH4 = N3.frac (13281191949266405350107335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f154bbc21ed1a55
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13281191949266405350107335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281191949266405350107335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH5)) = q11EdgeS005G019082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G019082TAtanDown ^ 2) 4 1 q11EdgeS005G019082TAtanH5 q11EdgeS005G019082TAtanH4
    q11EdgeS005G019082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_d02b73bd5123aa5d : q11EdgeS005G019082TAtanH3 = N3.frac (16057015241786863983167422348845155040456038413991) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanH3_exact : hsum (-q11EdgeS005G019082TAtanDown ^ 2) 3 3 = q11EdgeS005G019082TAtanH3 := by
  have hBridge1 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (-1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082TAtanH4 = N3.frac (13281191949266405350107335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f154bbc21ed1a55
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-1888007388279507962289 : Int) * (13281191949266405350107335 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2786109836152588153301544433422596537031365535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH4) = N3.frac (-2786109836152588153301544433422596537031365535) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2786109836152588153301544433422596537031365535 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16057015241786863983167422348845155040456038413991 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH4)) = N3.frac (16057015241786863983167422348845155040456038413991) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082TAtanH3 = N3.frac (16057015241786863983167422348845155040456038413991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d02b73bd5123aa5d
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (16057015241786863983167422348845155040456038413991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16057015241786863983167422348845155040456038413991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH4)) = q11EdgeS005G019082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G019082TAtanDown ^ 2) 3 2 q11EdgeS005G019082TAtanH4 q11EdgeS005G019082TAtanH3
    q11EdgeS005G019082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_d146003e5404911a : q11EdgeS005G019082TAtanH2 = N3.frac (135895645170884542032252675247051132227711056125359784999264236840541795757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanH2_exact : hsum (-q11EdgeS005G019082TAtanDown ^ 2) 2 4 = q11EdgeS005G019082TAtanH2 := by
  have hBridge1 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (-1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082TAtanH3 = N3.frac (16057015241786863983167422348845155040456038413991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d02b73bd5123aa5d
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-1888007388279507962289 : Int) * (16057015241786863983167422348845155040456038413991 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-30315763410210269132246462030718698201040786812574955219888131797985399 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH3) = N3.frac (-30315763410210269132246462030718698201040786812574955219888131797985399) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-30315763410210269132246462030718698201040786812574955219888131797985399 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135895645170884542032252675247051132227711056125359784999264236840541795757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH3)) = N3.frac (135895645170884542032252675247051132227711056125359784999264236840541795757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082TAtanH2 = N3.frac (135895645170884542032252675247051132227711056125359784999264236840541795757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d146003e5404911a
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (135895645170884542032252675247051132227711056125359784999264236840541795757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135895645170884542032252675247051132227711056125359784999264236840541795757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH3)) = q11EdgeS005G019082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G019082TAtanDown ^ 2) 2 3 q11EdgeS005G019082TAtanH3 q11EdgeS005G019082TAtanH2
    q11EdgeS005G019082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_8dd1f9d97ae8af6e : q11EdgeS005G019082TAtanH1 = N3.frac (821585292883197460363930699355224600584938174595553957201592085374670825871999885038428075781958441) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanH1_exact : hsum (-q11EdgeS005G019082TAtanDown ^ 2) 1 5 = q11EdgeS005G019082TAtanH1 := by
  have hBridge1 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (-1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082TAtanH2 = N3.frac (135895645170884542032252675247051132227711056125359784999264236840541795757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d146003e5404911a
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-1888007388279507962289 : Int) * (135895645170884542032252675247051132227711056125359784999264236840541795757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-256571982117640452717552506684321179034355503919119742672977878961256184515575573470775896207773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH2) = N3.frac (-256571982117640452717552506684321179034355503919119742672977878961256184515575573470775896207773) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-256571982117640452717552506684321179034355503919119742672977878961256184515575573470775896207773 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821585292883197460363930699355224600584938174595553957201592085374670825871999885038428075781958441 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH2)) = N3.frac (821585292883197460363930699355224600584938174595553957201592085374670825871999885038428075781958441) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082TAtanH1 = N3.frac (821585292883197460363930699355224600584938174595553957201592085374670825871999885038428075781958441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8dd1f9d97ae8af6e
  have hInt23 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (821585292883197460363930699355224600584938174595553957201592085374670825871999885038428075781958441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821585292883197460363930699355224600584938174595553957201592085374670825871999885038428075781958441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH2)) = q11EdgeS005G019082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G019082TAtanDown ^ 2) 1 4 q11EdgeS005G019082TAtanH2 q11EdgeS005G019082TAtanH1
    q11EdgeS005G019082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_bd07f955c2e03349 : q11EdgeS005G019082TAtanH0 = N3.frac (993649150029104720265098770519514300618125096269439365849872021516200576947189172703439686912722633534943233015469920539277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanH0_exact : hsum (-q11EdgeS005G019082TAtanDown ^ 2) 0 6 = q11EdgeS005G019082TAtanH0 := by
  have hBridge1 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (-1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082TAtanH1 = N3.frac (821585292883197460363930699355224600584938174595553957201592085374670825871999885038428075781958441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8dd1f9d97ae8af6e
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-1888007388279507962289 : Int) * (821585292883197460363930699355224600584938174595553957201592085374670825871999885038428075781958441 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-517053034355086752430110701645270998811633969811686589931830751948757529294687228973774100130431567879488194037864410483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH1) = N3.frac (-517053034355086752430110701645270998811633969811686589931830751948757529294687228973774100130431567879488194037864410483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-517053034355086752430110701645270998811633969811686589931830751948757529294687228973774100130431567879488194037864410483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993649150029104720265098770519514300618125096269439365849872021516200576947189172703439686912722633534943233015469920539277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH1)) = N3.frac (993649150029104720265098770519514300618125096269439365849872021516200576947189172703439686912722633534943233015469920539277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082TAtanH0 = N3.frac (993649150029104720265098770519514300618125096269439365849872021516200576947189172703439686912722633534943233015469920539277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd07f955c2e03349
  have hInt23 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (993649150029104720265098770519514300618125096269439365849872021516200576947189172703439686912722633534943233015469920539277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993649150029104720265098770519514300618125096269439365849872021516200576947189172703439686912722633534943233015469920539277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G019082TAtanDown ^ 2)) * q11EdgeS005G019082TAtanH1)) = q11EdgeS005G019082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G019082TAtanDown ^ 2) 0 5 q11EdgeS005G019082TAtanH1 q11EdgeS005G019082TAtanH0
    q11EdgeS005G019082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G019082TAtanP0_exact : (q11EdgeS005G019082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G019082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_de04166b72f669e7 : q11EdgeS005G019082TAtanP1 = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanP1_exact : (q11EdgeS005G019082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082TAtanP1 := by
  have hBridge1 : q11EdgeS005G019082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge9 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (1888007388279507962289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G019082TAtanP0 * (q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G019082TAtanP1 = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de04166b72f669e7
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1888007388279507962289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1888007388279507962289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082TAtanP0 * (q11EdgeS005G019082TAtanDown ^ 2)) = q11EdgeS005G019082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082TAtanDown ^ 2) 0 q11EdgeS005G019082TAtanP0 q11EdgeS005G019082TAtanP1 q11EdgeS005G019082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_741285e33eca8f32 : q11EdgeS005G019082TAtanP2 = N3.frac (3564571898198008739691039483246949046119521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanP2_exact : (q11EdgeS005G019082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082TAtanP2 := by
  have hBridge1 : q11EdgeS005G019082TAtanP1 = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de04166b72f669e7
  have hBridge2 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge9 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1888007388279507962289 : Int) * (1888007388279507962289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3564571898198008739691039483246949046119521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G019082TAtanP1 * (q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (3564571898198008739691039483246949046119521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G019082TAtanP2 = N3.frac (3564571898198008739691039483246949046119521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_741285e33eca8f32
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3564571898198008739691039483246949046119521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3564571898198008739691039483246949046119521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082TAtanP1 * (q11EdgeS005G019082TAtanDown ^ 2)) = q11EdgeS005G019082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082TAtanDown ^ 2) 1 q11EdgeS005G019082TAtanP1 q11EdgeS005G019082TAtanP2 q11EdgeS005G019082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_ddfabe5be047eaa2 : q11EdgeS005G019082TAtanP3 = N3.frac (6729938079851350615123209555638397508927806660278227597454743569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanP3_exact : (q11EdgeS005G019082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082TAtanP3 := by
  have hBridge1 : q11EdgeS005G019082TAtanP2 = N3.frac (3564571898198008739691039483246949046119521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_741285e33eca8f32
  have hBridge2 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge9 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3564571898198008739691039483246949046119521 : Int) * (1888007388279507962289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6729938079851350615123209555638397508927806660278227597454743569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G019082TAtanP2 * (q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (6729938079851350615123209555638397508927806660278227597454743569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G019082TAtanP3 = N3.frac (6729938079851350615123209555638397508927806660278227597454743569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddfabe5be047eaa2
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6729938079851350615123209555638397508927806660278227597454743569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6729938079851350615123209555638397508927806660278227597454743569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082TAtanP2 * (q11EdgeS005G019082TAtanDown ^ 2)) = q11EdgeS005G019082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082TAtanDown ^ 2) 2 q11EdgeS005G019082TAtanP2 q11EdgeS005G019082TAtanP3 q11EdgeS005G019082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d3b17906be68f72 : q11EdgeS005G019082TAtanP4 = N3.frac (12706172817422955182161360549775066562902516591486684764364575727474627309868217269441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanP4_exact : (q11EdgeS005G019082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082TAtanP4 := by
  have hBridge1 : q11EdgeS005G019082TAtanP3 = N3.frac (6729938079851350615123209555638397508927806660278227597454743569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddfabe5be047eaa2
  have hBridge2 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge9 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (6729938079851350615123209555638397508927806660278227597454743569 : Int) * (1888007388279507962289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12706172817422955182161360549775066562902516591486684764364575727474627309868217269441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G019082TAtanP3 * (q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (12706172817422955182161360549775066562902516591486684764364575727474627309868217269441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G019082TAtanP4 = N3.frac (12706172817422955182161360549775066562902516591486684764364575727474627309868217269441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d3b17906be68f72
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12706172817422955182161360549775066562902516591486684764364575727474627309868217269441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12706172817422955182161360549775066562902516591486684764364575727474627309868217269441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082TAtanP3 * (q11EdgeS005G019082TAtanDown ^ 2)) = q11EdgeS005G019082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082TAtanDown ^ 2) 3 q11EdgeS005G019082TAtanP3 q11EdgeS005G019082TAtanP4 q11EdgeS005G019082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_1bbeba5244a7d1d3 : q11EdgeS005G019082TAtanP5 = N3.frac (23989348156050790977403306765325562099011179660815660192583815202521215627060222382424769820214573580110449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanP5_exact : (q11EdgeS005G019082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082TAtanP5 := by
  have hBridge1 : q11EdgeS005G019082TAtanP4 = N3.frac (12706172817422955182161360549775066562902516591486684764364575727474627309868217269441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d3b17906be68f72
  have hBridge2 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge9 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (12706172817422955182161360549775066562902516591486684764364575727474627309868217269441 : Int) * (1888007388279507962289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23989348156050790977403306765325562099011179660815660192583815202521215627060222382424769820214573580110449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G019082TAtanP4 * (q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (23989348156050790977403306765325562099011179660815660192583815202521215627060222382424769820214573580110449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G019082TAtanP5 = N3.frac (23989348156050790977403306765325562099011179660815660192583815202521215627060222382424769820214573580110449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bbeba5244a7d1d3
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23989348156050790977403306765325562099011179660815660192583815202521215627060222382424769820214573580110449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23989348156050790977403306765325562099011179660815660192583815202521215627060222382424769820214573580110449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082TAtanP4 * (q11EdgeS005G019082TAtanDown ^ 2)) = q11EdgeS005G019082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082TAtanDown ^ 2) 4 q11EdgeS005G019082TAtanP4 q11EdgeS005G019082TAtanP5 q11EdgeS005G019082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ef5c808f1b71843 : q11EdgeS005G019082TAtanP6 = N3.frac (45292066558633284088320320400245708386692410478193445038520413271676126827728797414151712900363282963806177910114939099546857761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanP6_exact : (q11EdgeS005G019082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082TAtanP6 := by
  have hBridge1 : q11EdgeS005G019082TAtanP5 = N3.frac (23989348156050790977403306765325562099011179660815660192583815202521215627060222382424769820214573580110449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bbeba5244a7d1d3
  have hBridge2 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (43451206983 : Int) * (43451206983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1888007388279507962289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G019082TAtanDown ^ 2) = (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanDown) := pow_two q11EdgeS005G019082TAtanDown
  have hBridge9 : (q11EdgeS005G019082TAtanDown ^ 2) = N3.frac (1888007388279507962289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (23989348156050790977403306765325562099011179660815660192583815202521215627060222382424769820214573580110449 : Int) * (1888007388279507962289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (45292066558633284088320320400245708386692410478193445038520413271676126827728797414151712900363282963806177910114939099546857761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G019082TAtanP5 * (q11EdgeS005G019082TAtanDown ^ 2)) = N3.frac (45292066558633284088320320400245708386692410478193445038520413271676126827728797414151712900363282963806177910114939099546857761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G019082TAtanP6 = N3.frac (45292066558633284088320320400245708386692410478193445038520413271676126827728797414151712900363282963806177910114939099546857761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ef5c808f1b71843
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45292066558633284088320320400245708386692410478193445038520413271676126827728797414151712900363282963806177910114939099546857761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (45292066558633284088320320400245708386692410478193445038520413271676126827728797414151712900363282963806177910114939099546857761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082TAtanP5 * (q11EdgeS005G019082TAtanDown ^ 2)) = q11EdgeS005G019082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082TAtanDown ^ 2) 5 q11EdgeS005G019082TAtanP5 q11EdgeS005G019082TAtanP6 q11EdgeS005G019082TAtanP5_exact hBridge19
def q11EdgeS005G019082TAtanSeries : QI := ⟨((678543845207898707528107177934009987247296756199044589948469614225599866822548215266062743889586764102772042367356169954783576128562057416545259282115932862553 : Rat) / (5005 * 2 ^ 520)), ((678543845223523060537794837271855127418689508336600656611583611276899616383063562375346361379469329527230382643221826989425965353379247398654718872036542891943 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G019082TAtanShifted : QI := ⟨((824319697975740197997378442554820159820536476564998401267764811513246590843948329970915034828218056384880403257841147101961425342214828364151670493333306519894317636451118857 : Rat) / (477313995361328125 * 2 ^ 520)), ((164863939595446050483319431176871357536753149478787515435539404084454516291720669410547589777120036442055102978545405076872560665902269926014602236882487356273231632335514059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G019082TAtanPositive : QI := ⟨((349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G019082TAtanValue : QI := ⟨((9171049065 : Rat) / 8589934592), ((586947140161 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_cabda8301b9332c9 : q11EdgeS005G019082TAtanSeries.lo = N3.frac (678543845207898707528107177934009987247296756199044589948469614225599866822548215266062743889586764102772042367356169954783576128562057416545259282115932862553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_d44d652f048c794d : q11EdgeS005G019082TAtanSeries.hi = N3.frac (678543845223523060537794837271855127418689508336600656611583611276899616383063562375346361379469329527230382643221826989425965353379247398654718872036542891943) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G019082TAtanSeries_exact : atser q11EdgeS005G019082TAtanRatio = q11EdgeS005G019082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G019082TAtanRatio q11EdgeS005G019082TAtanDown q11EdgeS005G019082TAtanUp q11EdgeS005G019082TAtanH0 q11EdgeS005G019082TAtanP6 q11EdgeS005G019082TAtanSeries
    q11EdgeS005G019082TAtanDown_exact q11EdgeS005G019082TAtanUp_exact q11EdgeS005G019082TAtanH0_exact q11EdgeS005G019082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G019082TAtanSeries.lo = N3.frac (678543845207898707528107177934009987247296756199044589948469614225599866822548215266062743889586764102772042367356169954783576128562057416545259282115932862553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cabda8301b9332c9
      have hBridge3 : q11EdgeS005G019082TAtanSeries.hi = N3.frac (678543845223523060537794837271855127418689508336600656611583611276899616383063562375346361379469329527230382643221826989425965353379247398654718872036542891943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d44d652f048c794d
      have hBridge4 : q11EdgeS005G019082TAtanDown = N3.frac (43451206983) (1099511627776) := by simp only [q11EdgeS005G019082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G019082TAtanUp = N3.frac (5431400873) (137438953472) := by simp only [q11EdgeS005G019082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G019082TAtanH0 = N3.frac (993649150029104720265098770519514300618125096269439365849872021516200576947189172703439686912722633534943233015469920539277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bd07f955c2e03349
      have hBridge7 : q11EdgeS005G019082TAtanP6 = N3.frac (45292066558633284088320320400245708386692410478193445038520413271676126827728797414151712900363282963806177910114939099546857761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ef5c808f1b71843
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (43451206983 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G019082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (43451206983 : Int) * (993649150029104720265098770519514300618125096269439365849872021516200576947189172703439686912722633534943233015469920539277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (43175254886396649674421121308782234316786638399390211022911050910961060756676335003193691512101427405795675380910382758362687908171291 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanH0) = N3.frac (43175254886396649674421121308782234316786638399390211022911050910961060756676335003193691512101427405795675380910382758362687908171291) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (43451206983 : Int) * (45292066558633284088320320400245708386692410478193445038520413271676126827728797414151712900363282963806177910114939099546857761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1967994958726987332514646694515953679167630930443181388282584885138299598131403160231981250597676263953739933866526588134850158080470945063 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanP6) = N3.frac (1967994958726987332514646694515953679167630930443181388282584885138299598131403160231981250597676263953739933866526588134850158080470945063) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (1967994958726987332514646694515953679167630930443181388282584885138299598131403160231981250597676263953739933866526588134850158080470945063 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1967994958726987332514646694515953679167630930443181388282584885138299598131403160231981250597676263953739933866526588134850158080470945063 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (1967994958726987332514646694515953679167630930443181388282584885138299598131403160231981250597676263953739933866526588134850158080470945063) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt35 : ((43175254886396649674421121308782234316786638399390211022911050910961060756676335003193691512101427405795675380910382758362687908171291 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1967994958726987332514646694515953679167630930443181388282584885138299598131403160231981250597676263953739933866526588134850158080470945063 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (678543845207898707528107177934009987247296756199044589948469614225599866822548215266062743889586764102772042367356169954783576128562057416545259282115932862553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanH0) - ((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (678543845207898707528107177934009987247296756199044589948469614225599866822548215266062743889586764102772042367356169954783576128562057416545259282115932862553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt40 : ((43175254886396649674421121308782234316786638399390211022911050910961060756676335003193691512101427405795675380910382758362687908171291 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1967994958726987332514646694515953679167630930443181388282584885138299598131403160231981250597676263953739933866526588134850158080470945063 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (678543845207898709043463296153790233283574710976328922907545430666849535800138576822553434450767197481397605327566893199163325205787530280379881004078560561063 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanH0) + ((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (678543845207898709043463296153790233283574710976328922907545430666849535800138576822553434450767197481397605327566893199163325205787530280379881004078560561063) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((5431400873 : Int) * 1099511627776 - (43451206983 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G019082TAtanUp - q11EdgeS005G019082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt50 : ((678543845207898709043463296153790233283574710976328922907545430666849535800138576822553434450767197481397605327566893199163325205787530280379881004078560561063 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (678543845223523060537794837271855127418689508336600656611583611276899616383063562375346361379469329527230382643221826989425965353379247398654718872036542891943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanH0) + ((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G019082TAtanUp - q11EdgeS005G019082TAtanDown)) = N3.frac (678543845223523060537794837271855127418689508336600656611583611276899616383063562375346361379469329527230382643221826989425965353379247398654718872036542891943) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (678543845207898707528107177934009987247296756199044589948469614225599866822548215266062743889586764102772042367356169954783576128562057416545259282115932862553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (678543845207898707528107177934009987247296756199044589948469614225599866822548215266062743889586764102772042367356169954783576128562057416545259282115932862553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanH0) - ((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G019082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (678543845223523060537794837271855127418689508336600656611583611276899616383063562375346361379469329527230382643221826989425965353379247398654718872036542891943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (678543845223523060537794837271855127418689508336600656611583611276899616383063562375346361379469329527230382643221826989425965353379247398654718872036542891943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanH0) + ((q11EdgeS005G019082TAtanDown * q11EdgeS005G019082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G019082TAtanUp - q11EdgeS005G019082TAtanDown)) = q11EdgeS005G019082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_c1fcceda8c2453c4 : q11EdgeS005G019082TAtanShifted.lo = N3.frac (824319697975740197997378442554820159820536476564998401267764811513246590843948329970915034828218056384880403257841147101961425342214828364151670493333306519894317636451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_7c55be83b0d168bc : q11EdgeS005G019082TAtanShifted.hi = N3.frac (164863939595446050483319431176871357536753149478787515435539404084454516291720669410547589777120036442055102978545405076872560665902269926014602236882487356273231632335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G019082TAtanShifted_exact : atanS q11EdgeS005G019082TAtanReduced = q11EdgeS005G019082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G019082TAtanReduced q11EdgeS005G019082TAtanRatio q11EdgeS005G019082TAtanIndex q11EdgeS005G019082TAtanSeries q11EdgeS005G019082TAtanShifted
    q11EdgeS005G019082TAtanIndex_exact q11EdgeS005G019082TAtanRatio_exact q11EdgeS005G019082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G019082TAtanShifted.lo = N3.frac (824319697975740197997378442554820159820536476564998401267764811513246590843948329970915034828218056384880403257841147101961425342214828364151670493333306519894317636451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1fcceda8c2453c4
      have hBridge3 : q11EdgeS005G019082TAtanShifted.hi = N3.frac (164863939595446050483319431176871357536753149478787515435539404084454516291720669410547589777120036442055102978545405076872560665902269926014602236882487356273231632335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c55be83b0d168bc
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
      have hBridge22 : q11EdgeS005G019082TAtanSeries.lo = N3.frac (678543845207898707528107177934009987247296756199044589948469614225599866822548215266062743889586764102772042367356169954783576128562057416545259282115932862553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cabda8301b9332c9
      have hBridge23 : q11EdgeS005G019082TAtanSeries.hi = N3.frac (678543845223523060537794837271855127418689508336600656611583611276899616383063562375346361379469329527230382643221826989425965353379247398654718872036542891943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d44d652f048c794d
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((231823804500403058107 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (678543845207898707528107177934009987247296756199044589948469614225599866822548215266062743889586764102772042367356169954783576128562057416545259282115932862553 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (824319697975740197997378442554820159820536476564998401267764811513246590843948329970915034828218056384880403257841147101961425342214828364151670493333306519894317636451118857 : Int) * 500000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G019082TAtanSeries.lo) = N3.frac (824319697975740197997378442554820159820536476564998401267764811513246590843948329970915034828218056384880403257841147101961425342214828364151670493333306519894317636451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt32 : ((92729521800161223243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (678543845223523060537794837271855127418689508336600656611583611276899616383063562375346361379469329527230382643221826989425965353379247398654718872036542891943 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (164863939595446050483319431176871357536753149478787515435539404084454516291720669410547589777120036442055102978545405076872560665902269926014602236882487356273231632335514059 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G019082TAtanSeries.hi) = N3.frac (164863939595446050483319431176871357536753149478787515435539404084454516291720669410547589777120036442055102978545405076872560665902269926014602236882487356273231632335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (824319697975740197997378442554820159820536476564998401267764811513246590843948329970915034828218056384880403257841147101961425342214828364151670493333306519894317636451118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (824319697975740197997378442554820159820536476564998401267764811513246590843948329970915034828218056384880403257841147101961425342214828364151670493333306519894317636451118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G019082TAtanSeries.lo) = q11EdgeS005G019082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt39 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt40 : (164863939595446050483319431176871357536753149478787515435539404084454516291720669410547589777120036442055102978545405076872560665902269926014602236882487356273231632335514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (164863939595446050483319431176871357536753149478787515435539404084454516291720669410547589777120036442055102978545405076872560665902269926014602236882487356273231632335514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G019082TAtanSeries.hi) = q11EdgeS005G019082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G019082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_443abf053c05024b : q11EdgeS005G019082TAtanPositive.lo = N3.frac (349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed2c290e34b12b25 : q11EdgeS005G019082TAtanPositive.hi = N3.frac (1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082TAtanPositive_exact : atanP q11EdgeS005G019082TAtanMagnitude = q11EdgeS005G019082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082TAtanMagnitude q11EdgeS005G019082TAtanReduced q11EdgeS005G019082TAtanShifted q11EdgeS005G019082TAtanPositive q11EdgeS005G019082TAtanReduced_exact q11EdgeS005G019082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G019082TAtanMagnitude = N3.frac (227110011) (125000000) := by simp only [q11EdgeS005G019082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082TAtanShifted.lo = N3.frac (824319697975740197997378442554820159820536476564998401267764811513246590843948329970915034828218056384880403257841147101961425342214828364151670493333306519894317636451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1fcceda8c2453c4
  have hBridge3 : q11EdgeS005G019082TAtanShifted.hi = N3.frac (164863939595446050483319431176871357536753149478787515435539404084454516291720669410547589777120036442055102978545405076872560665902269926014602236882487356273231632335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c55be83b0d168bc
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (125000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 125000000 < (227110011 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G019082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (164863939595446050483319431176871357536753149478787515435539404084454516291720669410547589777120036442055102978545405076872560665902269926014602236882487356273231632335514059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082TAtanShifted.hi) = N3.frac (349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (824319697975740197997378442554820159820536476564998401267764811513246590843948329970915034828218056384880403257841147101961425342214828364151670493333306519894317636451118857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082TAtanShifted.lo) = N3.frac (1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G019082TAtanPositive.lo = N3.frac (349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_443abf053c05024b
  have hBridge46 : q11EdgeS005G019082TAtanPositive.hi = N3.frac (1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed2c290e34b12b25
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082TAtanShifted.hi) = q11EdgeS005G019082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082TAtanShifted.lo) = q11EdgeS005G019082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G019082TAtanValue_exact : atanI q11LiteralS005G019082T = q11EdgeS005G019082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G019082T q11EdgeS005G019082TAtanMagnitude q11EdgeS005G019082TAtanPositive q11EdgeS005G019082TAtanValue q11EdgeS005G019082TAtanMagnitude_exact q11EdgeS005G019082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G019082T = N3.frac (227110011) (125000000) := by simp only [q11LiteralS005G019082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082TAtanPositive.lo = N3.frac (349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_443abf053c05024b
  have hBridge3 : q11EdgeS005G019082TAtanPositive.hi = N3.frac (1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed2c290e34b12b25
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (125000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 125000000 ≤ (227110011 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G019082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt10 : (1173894280320 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 282123058682450647039812452061671086174335314378636037995617390830679438680009256552915200511607586749450473074849488352877199483413530568334125246736259803786796942925758464 rfl
  have hInt11 : (349833237703676103516079871664581941506123135275255296961966869841603642690161589536310320171766349146537715376962441465576977455425109971921037140420066958026433250601063989 : Int) * 1099511627776 < ((1173894280320 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45543341167953154148507836590771588962550554430274747431660075115743554340098666390900135730215419381353284006319274755145447896829597276304060364960277796213203057074241535 rfl
  have hBridge12 : (rdn q11EdgeS005G019082TAtanPositive.lo) = N3.frac (1173894280320) 1099511627776 := root129_rdn_cert (1173894280320 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((1173894280322 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1410615463117049437052066377146012412591049061331328877056592763299231476988603121157791873255069108699831694261091414310434339227888421886258561965837531889444454360204443647 rfl
  have hInt15 : (1749166188519870572007809731648706430423552954421526727598188704837266973701144901412035089741716569631679071925743660763556359191451290203227092577685543247719961418524184823 : Int) * 1099511627776 ≤ (1173894280322 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227716536134969568889535066116200963093380282713225050079794566432883488111936493561284807954045921954187091144752401229678897673327217336932366092645156110555545639795556352 rfl
  have hBridge16 : (rup q11EdgeS005G019082TAtanPositive.hi) = N3.frac (1173894280322) 1099511627776 := root129_rup_cert (1173894280322 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G019082TAtanValue.lo = N3.frac (9171049065) (8589934592) := by simp only [q11EdgeS005G019082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G019082TAtanValue.hi = N3.frac (586947140161) (549755813888) := by simp only [q11EdgeS005G019082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1173894280320 : Int) * 8589934592 = (9171049065 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G019082TAtanPositive.lo) = q11EdgeS005G019082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1173894280322 : Int) * 549755813888 = (586947140161 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G019082TAtanPositive.hi) = q11EdgeS005G019082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G019082T : QI := ⟨((9171049065 : Rat) / 4294967296), ((586947140161 : Rat) / 274877906944)⟩
theorem q11EdgeS005G019082T_exact : smul 2 (atanI q11LiteralS005G019082T) = q11EdgeS005G019082T := by
  exact q11TFromAtan082_exact q11LiteralS005G019082T q11EdgeS005G019082TAtanValue q11EdgeS005G019082T q11EdgeS005G019082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G019082TAtanValue.lo = N3.frac (9171049065) (8589934592) := by simp only [q11EdgeS005G019082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G019082TAtanValue.hi = N3.frac (586947140161) (549755813888) := by simp only [q11EdgeS005G019082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G019082T.lo = N3.frac (9171049065) (4294967296) := by simp only [q11EdgeS005G019082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G019082T.hi = N3.frac (586947140161) (274877906944) := by simp only [q11EdgeS005G019082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (9171049065 : Int) * (4294967296 : Int) = (9171049065 : Int) * 1 * 8589934592 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G019082TAtanValue.lo) = N3.frac (9171049065) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (9171049065 : Int) * 4294967296 = (9171049065 : Int) * 4294967296 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G019082TAtanValue.lo) = q11EdgeS005G019082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (586947140161 : Int) * (274877906944 : Int) = (586947140161 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G019082TAtanValue.hi) = N3.frac (586947140161) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (586947140161 : Int) * 274877906944 = (586947140161 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G019082TAtanValue.hi) = q11EdgeS005G019082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
