/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G031.LiteralCoordinates
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
public import N3IntBridge
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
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

def q11LiteralS005G031082FS00 : FS := ⟨((1 : Rat) / 1), ((-83252632923209889 : Rat) / 91065132923209889), ((0 : Rat) / 1), ((36903354125000000 : Rat) / 91065132923209889), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralS005G031082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 0 = q11LiteralS005G031082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S q11LiteralS005G031082FS00 ?_
  have hBridge1 : q11LiteralS005G031082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G031082FS00.c1 = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G031082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G031082FS00.s1 = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G031082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G031082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G031082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G031082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge17 : (1 : Rat) = q11LiteralS005G031082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInt14 hInt15 hInt16
  have hInt18 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (-83252632923209889 : Int) * 91065132923209889 = (-83252632923209889 : Int) * 91065132923209889 := by decide +kernel
  have hBridge21 : q11LiteralS005G031082C = q11LiteralS005G031082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : (0 : Rat) = q11LiteralS005G031082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (36903354125000000 : Int) * 91065132923209889 = (36903354125000000 : Int) * 91065132923209889 := by decide +kernel
  have hBridge29 : q11LiteralS005G031082S = q11LiteralS005G031082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInt26 hInt27 hInt28
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge33 : (0 : Rat) = q11LiteralS005G031082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInt30 hInt31 hInt32
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge37 : (0 : Rat) = q11LiteralS005G031082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInt34 hInt35 hInt36
  have hInt38 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge41 : (0 : Rat) = q11LiteralS005G031082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInt38 hInt39 hInt40
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge45 : (0 : Rat) = q11LiteralS005G031082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInt42 hInt43 hInt44
  simp only [q11FSFields081, pt]
  exact ⟨hBridge17, hBridge21, hBridge25, hBridge29, hBridge33, hBridge37, hBridge41, hBridge45⟩
def q11LiteralS005G031082FS01 : FS := ⟨((-83252632923209889 : Rat) / 91065132923209889), ((5569143342971576632047195147392321 : Rat) / 8292858434321885663297195147392321), ((36903354125000000 : Rat) / 91065132923209889), ((-6144602789207696930937884250000000 : Rat) / 8292858434321885663297195147392321), ⟨((-215225179263 : Rat) / 549755813888), ((-430450358523 : Rat) / 1099511627776)⟩, ⟨((190805521171 : Rat) / 1099511627776), ((190805521173 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G031082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 1 = q11LiteralS005G031082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 0 q11LiteralS005G031082FS00 q11LiteralS005G031082FS01
    q11LiteralS005G031082FS00_exact ?_
  have hBridge1 : q11LiteralS005G031082FS01.c0 = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G031082FS01.c1 = N3.frac (5569143342971576632047195147392321) (8292858434321885663297195147392321) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G031082FS01.s0 = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G031082FS01.s1 = N3.frac (-6144602789207696930937884250000000) (8292858434321885663297195147392321) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G031082FS01.v.lo = N3.frac (-215225179263) (549755813888) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G031082FS01.v.hi = N3.frac (-430450358523) (1099511627776) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G031082FS01.d.lo = N3.frac (190805521171) (1099511627776) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G031082FS01.d.hi = N3.frac (190805521173) (1099511627776) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G031082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G031082FS00.c1 = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G031082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G031082FS00.s1 = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G031082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G031082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G031082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G031082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G031082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-166505265846419778 : Int) * (-83252632923209889 : Int) * (8292858434321885663297195147392321 : Int) = (13862001777293462295344390294784642 : Int) * 91065132923209889 * 91065132923209889 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS00.c1) = N3.frac (13862001777293462295344390294784642) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((13862001777293462295344390294784642 : Int) * 1 - (1 : Int) * 8292858434321885663297195147392321) * (8292858434321885663297195147392321 : Int) = (5569143342971576632047195147392321 : Int) * 8292858434321885663297195147392321 * 1 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS00.c1) - q11LiteralS005G031082FS00.c0) = N3.frac (5569143342971576632047195147392321) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-166505265846419778 : Int) * (36903354125000000 : Int) * (8292858434321885663297195147392321 : Int) = (-6144602789207696930937884250000000 : Int) * 91065132923209889 * 91065132923209889 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS00.s1) = N3.frac (-6144602789207696930937884250000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-6144602789207696930937884250000000 : Int) * 1 - (0 : Int) * 8292858434321885663297195147392321) * (8292858434321885663297195147392321 : Int) = (-6144602789207696930937884250000000 : Int) * 8292858434321885663297195147392321 * 1 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS00.s1) - q11LiteralS005G031082FS00.s0) = N3.frac (-6144602789207696930937884250000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((0 : Nat) : Rat) + 1) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) * (36903354125000000 : Int) * (91065132923209889 : Int) = (36903354125000000 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge66 : ((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) = N3.frac (36903354125000000) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-83252632923209889 : Int) * 1 < (0 : Int) * 91065132923209889 := by decide +kernel
  have hBridge70 : q11LiteralS005G031082FS00.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-83252632923209889 : Int) * (470844197229 : Int) * (100127172534036314265290276864 : Int) = (-39199019115929375788079197581 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G031082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-39199019115929375788079197581) (100127172534036314265290276864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((0 : Int) * 100127172534036314265290276864 + (-39199019115929375788079197581 : Int) * 1) * (100127172534036314265290276864 : Int) = (-39199019115929375788079197581 : Int) * 1 * 100127172534036314265290276864 := by decide +kernel
  have hBridge80 : (q11LiteralS005G031082FS00.v.lo + (q11LiteralS005G031082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-39199019115929375788079197581) (100127172534036314265290276864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-83252632923209889 : Int) * (470844197227 : Int) * (100127172534036314265290276864 : Int) = (-39199019115762870522232777803 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G031082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-39199019115762870522232777803) (100127172534036314265290276864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (100127172534036314265290276864 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((0 : Int) * 100127172534036314265290276864 + (-39199019115762870522232777803 : Int) * 1) * (100127172534036314265290276864 : Int) = (-39199019115762870522232777803 : Int) * 1 * 100127172534036314265290276864 := by decide +kernel
  have hBridge90 : (q11LiteralS005G031082FS00.v.hi + (q11LiteralS005G031082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-39199019115762870522232777803) (100127172534036314265290276864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 91065132923209889 ≤ (36903354125000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (36903354125000000 : Int) * (470844197227 : Int) * (1564487070844317410395160576 : Int) = (271495783562020687677734375 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (271495783562020687677734375) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((0 : Int) * 1564487070844317410395160576 + (271495783562020687677734375 : Int) * 1) * (1564487070844317410395160576 : Int) = (271495783562020687677734375 : Int) * 1 * 1564487070844317410395160576 := by decide +kernel
  have hBridge104 : (q11LiteralS005G031082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (271495783562020687677734375) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (36903354125000000 : Int) * (470844197229 : Int) * (1564487070844317410395160576 : Int) = (271495783563173917494140625 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (271495783563173917494140625) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((0 : Int) * 1564487070844317410395160576 + (271495783563173917494140625 : Int) * 1) * (1564487070844317410395160576 : Int) = (271495783563173917494140625 : Int) * 1 * 1564487070844317410395160576 := by decide +kernel
  have hBridge114 : (q11LiteralS005G031082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (271495783563173917494140625) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (100127172534036314265290276864 : Nat) := by decide +kernel
  have hInt116 : (-430450358526 : Int) * 100127172534036314265290276864 ≤ (-39199019115929375788079197581 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-39199019115929375788079197581 : Int) * 1099511627776 < ((-430450358526 : Int) + 1) * 100127172534036314265290276864 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G031082FS00.v.lo + (q11LiteralS005G031082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-430450358526) 1099511627776 := root129_rdn_cert (-430450358526 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (100127172534036314265290276864 : Nat) := by decide +kernel
  have hInt120 : ((-430450358523 : Int) - 1) * 100127172534036314265290276864 < (-39199019115762870522232777803 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-39199019115762870522232777803 : Int) * 1099511627776 ≤ (-430450358523 : Int) * 100127172534036314265290276864 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G031082FS00.v.hi + (q11LiteralS005G031082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-430450358523) 1099511627776 := root129_rup_cert (-430450358523 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1564487070844317410395160576 : Nat) := by decide +kernel
  have hInt124 : (190805521171 : Int) * 1564487070844317410395160576 ≤ (271495783562020687677734375 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (271495783562020687677734375 : Int) * 1099511627776 < ((190805521171 : Int) + 1) * 1564487070844317410395160576 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G031082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (190805521171) 1099511627776 := root129_rdn_cert (190805521171 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (1564487070844317410395160576 : Nat) := by decide +kernel
  have hInt128 : ((190805521173 : Int) - 1) * 1564487070844317410395160576 < (271495783563173917494140625 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (271495783563173917494140625 : Int) * 1099511627776 ≤ (190805521173 : Int) * 1564487070844317410395160576 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G031082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (190805521173) 1099511627776 := root129_rup_cert (190805521173 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-83252632923209889 : Int) * 91065132923209889 = (-83252632923209889 : Int) * 91065132923209889 := by decide +kernel
  have hBridge134 : q11LiteralS005G031082FS00.c1 = q11LiteralS005G031082FS01.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (5569143342971576632047195147392321 : Int) * 8292858434321885663297195147392321 = (5569143342971576632047195147392321 : Int) * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS00.c1) - q11LiteralS005G031082FS00.c0) = q11LiteralS005G031082FS01.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (36903354125000000 : Int) * 91065132923209889 = (36903354125000000 : Int) * 91065132923209889 := by decide +kernel
  have hBridge142 : q11LiteralS005G031082FS00.s1 = q11LiteralS005G031082FS01.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-6144602789207696930937884250000000 : Int) * 8292858434321885663297195147392321 = (-6144602789207696930937884250000000 : Int) * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS00.s1) - q11LiteralS005G031082FS00.s0) = q11LiteralS005G031082FS01.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-430450358526 : Int) * 549755813888 = (-215225179263 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G031082FS00.v.lo + (q11LiteralS005G031082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G031082FS01.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-430450358523 : Int) * 1099511627776 = (-430450358523 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G031082FS00.v.hi + (q11LiteralS005G031082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G031082FS01.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (190805521171 : Int) * 1099511627776 = (190805521171 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G031082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G031082FS01.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (190805521173 : Int) * 1099511627776 = (190805521173 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G031082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G031082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G031082FS01.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G031082FS02 : FS := ⟨((5569143342971576632047195147392321 : Rat) / 8292858434321885663297195147392321), ((-236889393741556295279426326009313503374275309862369 : Rat) / 755190255634884763060088484810336073686775309862369), ((-6144602789207696930937884250000000 : Rat) / 8292858434321885663297195147392321), ((717074429427406445394441840117851176506022375000000 : Rat) / 755190255634884763060088484810336073686775309862369), ⟨((-159041369265 : Rat) / 549755813888), ((-318082738525 : Rat) / 1099511627776)⟩, ⟨((-28575802855 : Rat) / 549755813888), ((-57151605705 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G031082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 2 = q11LiteralS005G031082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 1 q11LiteralS005G031082FS01 q11LiteralS005G031082FS02
    q11LiteralS005G031082FS01_exact ?_
  have hBridge1 : q11LiteralS005G031082FS02.c0 = N3.frac (5569143342971576632047195147392321) (8292858434321885663297195147392321) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G031082FS02.c1 = N3.frac (-236889393741556295279426326009313503374275309862369) (755190255634884763060088484810336073686775309862369) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G031082FS02.s0 = N3.frac (-6144602789207696930937884250000000) (8292858434321885663297195147392321) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G031082FS02.s1 = N3.frac (717074429427406445394441840117851176506022375000000) (755190255634884763060088484810336073686775309862369) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G031082FS02.v.lo = N3.frac (-159041369265) (549755813888) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G031082FS02.v.hi = N3.frac (-318082738525) (1099511627776) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G031082FS02.d.lo = N3.frac (-28575802855) (549755813888) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G031082FS02.d.hi = N3.frac (-57151605705) (1099511627776) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) (137438953472) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge16 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) (137438953472) := hBridge15.trans hBridge14
  have hBridge17 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G031082FS01.c0 = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G031082FS01.c1 = N3.frac (5569143342971576632047195147392321) (8292858434321885663297195147392321) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G031082FS01.s0 = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G031082FS01.s1 = N3.frac (-6144602789207696930937884250000000) (8292858434321885663297195147392321) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G031082FS01.v.lo = N3.frac (-215225179263) (549755813888) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G031082FS01.v.hi = N3.frac (-430450358523) (1099511627776) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G031082FS01.d.lo = N3.frac (190805521171) (1099511627776) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G031082FS01.d.hi = N3.frac (190805521173) (1099511627776) := by simp only [q11LiteralS005G031082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-166505265846419778 : Int) * (5569143342971576632047195147392321 : Int) * (755190255634884763060088484810336073686775309862369 : Int) = (-927291692858301326595005473730647069248550619724738 : Int) * 91065132923209889 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS01.c1) = N3.frac (-927291692858301326595005473730647069248550619724738) (755190255634884763060088484810336073686775309862369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-927291692858301326595005473730647069248550619724738 : Int) * 91065132923209889 - (-83252632923209889 : Int) * 755190255634884763060088484810336073686775309862369) * (755190255634884763060088484810336073686775309862369 : Int) = (-236889393741556295279426326009313503374275309862369 : Int) * 755190255634884763060088484810336073686775309862369 * 91065132923209889 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS01.c1) - q11LiteralS005G031082FS01.c0) = N3.frac (-236889393741556295279426326009313503374275309862369) (755190255634884763060088484810336073686775309862369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-166505265846419778 : Int) * (-6144602789207696930937884250000000 : Int) * (755190255634884763060088484810336073686775309862369 : Int) = (1023108720937680046264858747761301568674696500000000 : Int) * 91065132923209889 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS01.s1) = N3.frac (1023108720937680046264858747761301568674696500000000) (755190255634884763060088484810336073686775309862369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1023108720937680046264858747761301568674696500000000 : Int) * 91065132923209889 - (36903354125000000 : Int) * 755190255634884763060088484810336073686775309862369) * (755190255634884763060088484810336073686775309862369 : Int) = (717074429427406445394441840117851176506022375000000 : Int) * 755190255634884763060088484810336073686775309862369 * 91065132923209889 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS01.s1) - q11LiteralS005G031082FS01.s0) = N3.frac (717074429427406445394441840117851176506022375000000) (755190255634884763060088484810336073686775309862369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((1 : Nat) : Rat) + 1) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2 : Int) * (-6144602789207696930937884250000000 : Int) * (8292858434321885663297195147392321 : Int) = (-12289205578415393861875768500000000 : Int) * 1 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge66 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) = N3.frac (-12289205578415393861875768500000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (8292858434321885663297195147392321 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 8292858434321885663297195147392321 ≤ (5569143342971576632047195147392321 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G031082FS01.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1139761784504648411549207061970557388049088512 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5569143342971576632047195147392321 : Int) * (20915442193 : Int) * (1139761784504648411549207061970557388049088512 : Int) = (116481095654452783889652741353074204567599953 : Int) * 8292858434321885663297195147392321 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralS005G031082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (116481095654452783889652741353074204567599953) (1139761784504648411549207061970557388049088512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1139761784504648411549207061970557388049088512 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4559047138018593646196828247882229552196354048 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-215225179263 : Int) * 1139761784504648411549207061970557388049088512 + (116481095654452783889652741353074204567599953 : Int) * 549755813888) * (4559047138018593646196828247882229552196354048 : Int) = (-1318907560511798218168717519830309175944239611 : Int) * 549755813888 * 1139761784504648411549207061970557388049088512 := by decide +kernel
  have hBridge80 : (q11LiteralS005G031082FS01.v.lo + (q11LiteralS005G031082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-1318907560511798218168717519830309175944239611) (4559047138018593646196828247882229552196354048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (9118094276037187292393656495764459104392708096 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (5569143342971576632047195147392321 : Int) * (167323537545 : Int) * (9118094276037187292393656495764459104392708096 : Int) = (931848765241191414460193507456640831688191945 : Int) * 8292858434321885663297195147392321 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G031082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (931848765241191414460193507456640831688191945) (9118094276037187292393656495764459104392708096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (9118094276037187292393656495764459104392708096 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (4559047138018593646196828247882229552196354048 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-430450358523 : Int) * 9118094276037187292393656495764459104392708096 + (931848765241191414460193507456640831688191945 : Int) * 1099511627776) * (4559047138018593646196828247882229552196354048 : Int) = (-1318907560496574358845748903019339785649454969 : Int) * 1099511627776 * 9118094276037187292393656495764459104392708096 := by decide +kernel
  have hBridge90 : (q11LiteralS005G031082FS01.v.hi + (q11LiteralS005G031082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-1318907560496574358845748903019339785649454969) (4559047138018593646196828247882229552196354048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (8292858434321885663297195147392321 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-12289205578415393861875768500000000 : Int) * 1 < (0 : Int) * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge94 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (35617555765770262860912720686579918376534016 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-12289205578415393861875768500000000 : Int) * (167323537545 : Int) * (35617555765770262860912720686579918376534016 : Int) = (-8032317777336764048646612088810462236328125 : Int) * 8292858434321885663297195147392321 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-8032317777336764048646612088810462236328125) (35617555765770262860912720686579918376534016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (35617555765770262860912720686579918376534016 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (9118094276037187292393656495764459104392708096 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((190805521171 : Int) * 35617555765770262860912720686579918376534016 + (-8032317777336764048646612088810462236328125 : Int) * 1099511627776) * (9118094276037187292393656495764459104392708096 : Int) = (-473950175440101128496638348374794362491672109 : Int) * 1099511627776 * 35617555765770262860912720686579918376534016 := by decide +kernel
  have hBridge104 : (q11LiteralS005G031082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-473950175440101128496638348374794362491672109) (9118094276037187292393656495764459104392708096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (4452194470721282857614090085822489797066752 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-12289205578415393861875768500000000 : Int) * (20915442193 : Int) * (4452194470721282857614090085822489797066752 : Int) = (-1004039722161094917419490869567188751953125 : Int) * 8292858434321885663297195147392321 * 137438953472 := by decide +kernel
  have hBridge109 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-1004039722161094917419490869567188751953125) (4452194470721282857614090085822489797066752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (4452194470721282857614090085822489797066752 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (9118094276037187292393656495764459104392708096 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((190805521173 : Int) * 4452194470721282857614090085822489797066752 + (-1004039722161094917419490869567188751953125 : Int) * 1099511627776) * (9118094276037187292393656495764459104392708096 : Int) = (-473950175411226206049579183186324203696887467 : Int) * 1099511627776 * 4452194470721282857614090085822489797066752 := by decide +kernel
  have hBridge114 : (q11LiteralS005G031082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-473950175411226206049579183186324203696887467) (9118094276037187292393656495764459104392708096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (4559047138018593646196828247882229552196354048 : Nat) := by decide +kernel
  have hInt116 : (-318082738530 : Int) * 4559047138018593646196828247882229552196354048 ≤ (-1318907560511798218168717519830309175944239611 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1318907560511798218168717519830309175944239611 : Int) * 1099511627776 < ((-318082738530 : Int) + 1) * 4559047138018593646196828247882229552196354048 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G031082FS01.v.lo + (q11LiteralS005G031082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-318082738530) 1099511627776 := root129_rdn_cert (-318082738530 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (4559047138018593646196828247882229552196354048 : Nat) := by decide +kernel
  have hInt120 : ((-318082738525 : Int) - 1) * 4559047138018593646196828247882229552196354048 < (-1318907560496574358845748903019339785649454969 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-1318907560496574358845748903019339785649454969 : Int) * 1099511627776 ≤ (-318082738525 : Int) * 4559047138018593646196828247882229552196354048 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G031082FS01.v.hi + (q11LiteralS005G031082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-318082738525) 1099511627776 := root129_rup_cert (-318082738525 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (9118094276037187292393656495764459104392708096 : Nat) := by decide +kernel
  have hInt124 : (-57151605710 : Int) * 9118094276037187292393656495764459104392708096 ≤ (-473950175440101128496638348374794362491672109 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (-473950175440101128496638348374794362491672109 : Int) * 1099511627776 < ((-57151605710 : Int) + 1) * 9118094276037187292393656495764459104392708096 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G031082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-57151605710) 1099511627776 := root129_rdn_cert (-57151605710 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (9118094276037187292393656495764459104392708096 : Nat) := by decide +kernel
  have hInt128 : ((-57151605705 : Int) - 1) * 9118094276037187292393656495764459104392708096 < (-473950175411226206049579183186324203696887467 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (-473950175411226206049579183186324203696887467 : Int) * 1099511627776 ≤ (-57151605705 : Int) * 9118094276037187292393656495764459104392708096 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G031082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-57151605705) 1099511627776 := root129_rup_cert (-57151605705 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (5569143342971576632047195147392321 : Int) * 8292858434321885663297195147392321 = (5569143342971576632047195147392321 : Int) * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge134 : q11LiteralS005G031082FS01.c1 = q11LiteralS005G031082FS02.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-236889393741556295279426326009313503374275309862369 : Int) * 755190255634884763060088484810336073686775309862369 = (-236889393741556295279426326009313503374275309862369 : Int) * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS01.c1) - q11LiteralS005G031082FS01.c0) = q11LiteralS005G031082FS02.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-6144602789207696930937884250000000 : Int) * 8292858434321885663297195147392321 = (-6144602789207696930937884250000000 : Int) * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge142 : q11LiteralS005G031082FS01.s1 = q11LiteralS005G031082FS02.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (717074429427406445394441840117851176506022375000000 : Int) * 755190255634884763060088484810336073686775309862369 = (717074429427406445394441840117851176506022375000000 : Int) * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS01.s1) - q11LiteralS005G031082FS01.s0) = q11LiteralS005G031082FS02.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-318082738530 : Int) * 549755813888 = (-159041369265 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G031082FS01.v.lo + (q11LiteralS005G031082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G031082FS02.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-318082738525 : Int) * 1099511627776 = (-318082738525 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G031082FS01.v.hi + (q11LiteralS005G031082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G031082FS02.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-57151605710 : Int) * 549755813888 = (-28575802855 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G031082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G031082FS02.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (-57151605705 : Int) * 1099511627776 = (-57151605705 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G031082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G031082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G031082FS02.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G031082FS03 : FS := ⟨((-236889393741556295279426326009313503374275309862369 : Rat) / 755190255634884763060088484810336073686775309862369), ((-6740785862574380775097663390049885612864190844774935596313710232959 : Rat) / 68771501011703636831419268433428839906576472888021189403686289767041), ((717074429427406445394441840117851176506022375000000 : Rat) / 755190255634884763060088484810336073686775309862369), ((-68440347437441254602585534906790907323745322325380432873688500000000 : Rat) / 68771501011703636831419268433428839906576472888021189403686289767041), ⟨((-338329701275 : Rat) / 1099511627776), ((-338329701269 : Rat) / 1099511627776)⟩, ⟨((126713687219 : Rat) / 1099511627776), ((31678421807 : Rat) / 274877906944)⟩⟩
theorem q11LiteralS005G031082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 3 = q11LiteralS005G031082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 2 q11LiteralS005G031082FS02 q11LiteralS005G031082FS03
    q11LiteralS005G031082FS02_exact ?_
  have hBridge1 : q11LiteralS005G031082FS03.c0 = N3.frac (-236889393741556295279426326009313503374275309862369) (755190255634884763060088484810336073686775309862369) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G031082FS03.c1 = N3.frac (-6740785862574380775097663390049885612864190844774935596313710232959) (68771501011703636831419268433428839906576472888021189403686289767041) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G031082FS03.s0 = N3.frac (717074429427406445394441840117851176506022375000000) (755190255634884763060088484810336073686775309862369) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G031082FS03.s1 = N3.frac (-68440347437441254602585534906790907323745322325380432873688500000000) (68771501011703636831419268433428839906576472888021189403686289767041) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G031082FS03.v.lo = N3.frac (-338329701275) (1099511627776) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G031082FS03.v.hi = N3.frac (-338329701269) (1099511627776) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G031082FS03.d.lo = N3.frac (126713687219) (1099511627776) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G031082FS03.d.hi = N3.frac (31678421807) (274877906944) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G031082FS02.c0 = N3.frac (5569143342971576632047195147392321) (8292858434321885663297195147392321) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G031082FS02.c1 = N3.frac (-236889393741556295279426326009313503374275309862369) (755190255634884763060088484810336073686775309862369) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G031082FS02.s0 = N3.frac (-6144602789207696930937884250000000) (8292858434321885663297195147392321) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G031082FS02.s1 = N3.frac (717074429427406445394441840117851176506022375000000) (755190255634884763060088484810336073686775309862369) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G031082FS02.v.lo = N3.frac (-159041369265) (549755813888) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G031082FS02.v.hi = N3.frac (-318082738525) (1099511627776) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G031082FS02.d.lo = N3.frac (-28575802855) (549755813888) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G031082FS02.d.hi = N3.frac (-57151605705) (1099511627776) := by simp only [q11LiteralS005G031082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-166505265846419778 : Int) * (-236889393741556295279426326009313503374275309862369 : Int) * (68771501011703636831419268433428839906576472888021189403686289767041 : Int) = (39443331481135040519201798285071616175570866110047222557372579534082 : Int) * 91065132923209889 * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS02.c1) = N3.frac (39443331481135040519201798285071616175570866110047222557372579534082) (68771501011703636831419268433428839906576472888021189403686289767041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((39443331481135040519201798285071616175570866110047222557372579534082 : Int) * 8292858434321885663297195147392321 - (5569143342971576632047195147392321 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041) * (68771501011703636831419268433428839906576472888021189403686289767041 : Int) = (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS02.c1) - q11LiteralS005G031082FS02.c0) = N3.frac (-6740785862574380775097663390049885612864190844774935596313710232959) (68771501011703636831419268433428839906576472888021189403686289767041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-166505265846419778 : Int) * (717074429427406445394441840117851176506022375000000 : Int) * (68771501011703636831419268433428839906576472888021189403686289767041 : Int) = (-119396668503480087818531598742443026121160116300570649310532750000000 : Int) * 91065132923209889 * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS02.s1) = N3.frac (-119396668503480087818531598742443026121160116300570649310532750000000) (68771501011703636831419268433428839906576472888021189403686289767041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-119396668503480087818531598742443026121160116300570649310532750000000 : Int) * 8292858434321885663297195147392321 - (-6144602789207696930937884250000000 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041) * (68771501011703636831419268433428839906576472888021189403686289767041 : Int) = (-68440347437441254602585534906790907323745322325380432873688500000000 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS02.s1) - q11LiteralS005G031082FS02.s0) = N3.frac (-68440347437441254602585534906790907323745322325380432873688500000000) (68771501011703636831419268433428839906576472888021189403686289767041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((2 : Nat) : Rat) + 1) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3 : Int) * (717074429427406445394441840117851176506022375000000 : Int) * (755190255634884763060088484810336073686775309862369 : Int) = (2151223288282219336183325520353553529518067125000000 : Int) * 1 * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge66 : ((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) = N3.frac (2151223288282219336183325520353553529518067125000000) (755190255634884763060088484810336073686775309862369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (755190255634884763060088484810336073686775309862369 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-236889393741556295279426326009313503374275309862369 : Int) * 1 < (0 : Int) * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge70 : q11LiteralS005G031082FS02.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (830340467253685702162377964832406067008959002511140125717561344 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-236889393741556295279426326009313503374275309862369 : Int) * (64546194869 : Int) * (830340467253685702162377964832406067008959002511140125717561344 : Int) = (-15290308970841761658439556445125872497709063192031827043984661 : Int) * 755190255634884763060088484810336073686775309862369 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G031082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (-15290308970841761658439556445125872497709063192031827043984661) (830340467253685702162377964832406067008959002511140125717561344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (830340467253685702162377964832406067008959002511140125717561344 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (830340467253685702162377964832406067008959002511140125717561344 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-159041369265 : Int) * 830340467253685702162377964832406067008959002511140125717561344 + (-15290308970841761658439556445125872497709063192031827043984661 : Int) * 549755813888) * (830340467253685702162377964832406067008959002511140125717561344 : Int) = (-255503293594356670893562684637715878465646427197843475957362231 : Int) * 549755813888 * 830340467253685702162377964832406067008959002511140125717561344 := by decide +kernel
  have hBridge80 : (q11LiteralS005G031082FS02.v.lo + (q11LiteralS005G031082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-255503293594356670893562684637715878465646427197843475957362231) (830340467253685702162377964832406067008959002511140125717561344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (207585116813421425540594491208101516752239750627785031429390336 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-236889393741556295279426326009313503374275309862369 : Int) * (16136548717 : Int) * (207585116813421425540594491208101516752239750627785031429390336 : Int) = (-3822577242651218066174500037461611542924937422164387933530573 : Int) * 755190255634884763060088484810336073686775309862369 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G031082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (-3822577242651218066174500037461611542924937422164387933530573) (207585116813421425540594491208101516752239750627785031429390336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (207585116813421425540594491208101516752239750627785031429390336 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (830340467253685702162377964832406067008959002511140125717561344 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-318082738525 : Int) * 207585116813421425540594491208101516752239750627785031429390336 + (-3822577242651218066174500037461611542924937422164387933530573 : Int) * 1099511627776) * (830340467253685702162377964832406067008959002511140125717561344 : Int) = (-255503293590343830221646704527136009715585433326035324098188017 : Int) * 1099511627776 * 207585116813421425540594491208101516752239750627785031429390336 := by decide +kernel
  have hBridge90 : (q11LiteralS005G031082FS02.v.hi + (q11LiteralS005G031082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-255503293590343830221646704527136009715585433326035324098188017) (830340467253685702162377964832406067008959002511140125717561344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (755190255634884763060088484810336073686775309862369 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 755190255634884763060088484810336073686775309862369 ≤ (2151223288282219336183325520353553529518067125000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (3243517450209709774071788925126586199253746103559141116084224 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2151223288282219336183325520353553529518067125000000 : Int) * (16136548717 : Int) * (3243517450209709774071788925126586199253746103559141116084224 : Int) = (542395615507983868175025517222726431142743557722478572265625 : Int) * 755190255634884763060088484810336073686775309862369 * 274877906944 := by decide +kernel
  have hBridge99 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (542395615507983868175025517222726431142743557722478572265625) (3243517450209709774071788925126586199253746103559141116084224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (3243517450209709774071788925126586199253746103559141116084224 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (415170233626842851081188982416203033504479501255570062858780672 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((-28575802855 : Int) * 3243517450209709774071788925126586199253746103559141116084224 + (542395615507983868175025517222726431142743557722478572265625 : Int) * 549755813888) * (415170233626842851081188982416203033504479501255570062858780672 : Int) = (47846470921982415276554791143713157478303131113168663522736505 : Int) * 549755813888 * 3243517450209709774071788925126586199253746103559141116084224 := by decide +kernel
  have hBridge104 : (q11LiteralS005G031082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (47846470921982415276554791143713157478303131113168663522736505) (415170233626842851081188982416203033504479501255570062858780672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (12974069800838839096287155700506344797014984414236564464336896 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (2151223288282219336183325520353553529518067125000000 : Int) * (64546194869 : Int) * (12974069800838839096287155700506344797014984414236564464336896 : Int) = (2169582462065548336579511746018770185826498504788634087890625 : Int) * 755190255634884763060088484810336073686775309862369 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (2169582462065548336579511746018770185826498504788634087890625) (12974069800838839096287155700506344797014984414236564464336896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (12974069800838839096287155700506344797014984414236564464336896 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (830340467253685702162377964832406067008959002511140125717561344 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((-57151605705 : Int) * 12974069800838839096287155700506344797014984414236564464336896 + (2169582462065548336579511746018770185826498504788634087890625 : Int) * 1099511627776) * (830340467253685702162377964832406067008959002511140125717561344 : Int) = (95692941849892005119566225438910082901011496124289270719784855 : Int) * 1099511627776 * 12974069800838839096287155700506344797014984414236564464336896 := by decide +kernel
  have hBridge114 : (q11LiteralS005G031082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (95692941849892005119566225438910082901011496124289270719784855) (830340467253685702162377964832406067008959002511140125717561344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (830340467253685702162377964832406067008959002511140125717561344 : Nat) := by decide +kernel
  have hInt116 : (-338329701275 : Int) * 830340467253685702162377964832406067008959002511140125717561344 ≤ (-255503293594356670893562684637715878465646427197843475957362231 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-255503293594356670893562684637715878465646427197843475957362231 : Int) * 1099511627776 < ((-338329701275 : Int) + 1) * 830340467253685702162377964832406067008959002511140125717561344 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G031082FS02.v.lo + (q11LiteralS005G031082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-338329701275) 1099511627776 := root129_rdn_cert (-338329701275 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (830340467253685702162377964832406067008959002511140125717561344 : Nat) := by decide +kernel
  have hInt120 : ((-338329701269 : Int) - 1) * 830340467253685702162377964832406067008959002511140125717561344 < (-255503293590343830221646704527136009715585433326035324098188017 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-255503293590343830221646704527136009715585433326035324098188017 : Int) * 1099511627776 ≤ (-338329701269 : Int) * 830340467253685702162377964832406067008959002511140125717561344 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G031082FS02.v.hi + (q11LiteralS005G031082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-338329701269) 1099511627776 := root129_rup_cert (-338329701269 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (415170233626842851081188982416203033504479501255570062858780672 : Nat) := by decide +kernel
  have hInt124 : (126713687219 : Int) * 415170233626842851081188982416203033504479501255570062858780672 ≤ (47846470921982415276554791143713157478303131113168663522736505 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (47846470921982415276554791143713157478303131113168663522736505 : Int) * 1099511627776 < ((126713687219 : Int) + 1) * 415170233626842851081188982416203033504479501255570062858780672 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G031082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (126713687219) 1099511627776 := root129_rdn_cert (126713687219 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (830340467253685702162377964832406067008959002511140125717561344 : Nat) := by decide +kernel
  have hInt128 : ((126713687228 : Int) - 1) * 830340467253685702162377964832406067008959002511140125717561344 < (95692941849892005119566225438910082901011496124289270719784855 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (95692941849892005119566225438910082901011496124289270719784855 : Int) * 1099511627776 ≤ (126713687228 : Int) * 830340467253685702162377964832406067008959002511140125717561344 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G031082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (126713687228) 1099511627776 := root129_rup_cert (126713687228 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-236889393741556295279426326009313503374275309862369 : Int) * 755190255634884763060088484810336073686775309862369 = (-236889393741556295279426326009313503374275309862369 : Int) * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge134 : q11LiteralS005G031082FS02.c1 = q11LiteralS005G031082FS03.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 = (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS02.c1) - q11LiteralS005G031082FS02.c0) = q11LiteralS005G031082FS03.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (717074429427406445394441840117851176506022375000000 : Int) * 755190255634884763060088484810336073686775309862369 = (717074429427406445394441840117851176506022375000000 : Int) * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge142 : q11LiteralS005G031082FS02.s1 = q11LiteralS005G031082FS03.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-68440347437441254602585534906790907323745322325380432873688500000000 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 = (-68440347437441254602585534906790907323745322325380432873688500000000 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS02.s1) - q11LiteralS005G031082FS02.s0) = q11LiteralS005G031082FS03.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-338329701275 : Int) * 1099511627776 = (-338329701275 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G031082FS02.v.lo + (q11LiteralS005G031082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G031082FS03.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-338329701269 : Int) * 1099511627776 = (-338329701269 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G031082FS02.v.hi + (q11LiteralS005G031082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G031082FS03.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (126713687219 : Int) * 1099511627776 = (126713687219 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G031082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G031082FS03.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (126713687228 : Int) * 274877906944 = (31678421807 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G031082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G031082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G031082FS03.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G031082FS04 : FS := ⟨((-6740785862574380775097663390049885612864190844774935596313710232959 : Rat) / 68771501011703636831419268433428839906576472888021189403686289767041), ((3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Rat) / 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449), ((-68440347437441254602585534906790907323745322325380432873688500000000 : Rat) / 68771501011703636831419268433428839906576472888021189403686289767041), ((5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Rat) / 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449), ⟨((-339952076465 : Rat) / 1099511627776), ((-169976038229 : Rat) / 549755813888)⟩, ⟨((60824680279 : Rat) / 1099511627776), ((60824680293 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G031082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 4 = q11LiteralS005G031082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 3 q11LiteralS005G031082FS03 q11LiteralS005G031082FS04
    q11LiteralS005G031082FS03_exact ?_
  have hBridge1 : q11LiteralS005G031082FS04.c0 = N3.frac (-6740785862574380775097663390049885612864190844774935596313710232959) (68771501011703636831419268433428839906576472888021189403686289767041) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G031082FS04.c1 = N3.frac (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G031082FS04.s0 = N3.frac (-68440347437441254602585534906790907323745322325380432873688500000000) (68771501011703636831419268433428839906576472888021189403686289767041) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G031082FS04.s1 = N3.frac (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G031082FS04.v.lo = N3.frac (-339952076465) (1099511627776) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G031082FS04.v.hi = N3.frac (-169976038229) (549755813888) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G031082FS04.d.lo = N3.frac (60824680279) (1099511627776) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G031082FS04.d.hi = N3.frac (60824680293) (1099511627776) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G031082FS03.c0 = N3.frac (-236889393741556295279426326009313503374275309862369) (755190255634884763060088484810336073686775309862369) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G031082FS03.c1 = N3.frac (-6740785862574380775097663390049885612864190844774935596313710232959) (68771501011703636831419268433428839906576472888021189403686289767041) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G031082FS03.s0 = N3.frac (717074429427406445394441840117851176506022375000000) (755190255634884763060088484810336073686775309862369) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G031082FS03.s1 = N3.frac (-68440347437441254602585534906790907323745322325380432873688500000000) (68771501011703636831419268433428839906576472888021189403686289767041) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G031082FS03.v.lo = N3.frac (-338329701275) (1099511627776) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G031082FS03.v.hi = N3.frac (-338329701269) (1099511627776) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G031082FS03.d.lo = N3.frac (126713687219) (1099511627776) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G031082FS03.d.hi = N3.frac (31678421807) (274877906944) := by simp only [q11LiteralS005G031082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-166505265846419778 : Int) * (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) = (1122376342061735326514287727786686742114391094985726875806180792868198262872485063102 : Int) * 91065132923209889 * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS03.c1) = N3.frac (1122376342061735326514287727786686742114391094985726875806180792868198262872485063102) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1122376342061735326514287727786686742114391094985726875806180792868198262872485063102 : Int) * 755190255634884763060088484810336073686775309862369 - (-236889393741556295279426326009313503374275309862369 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) * (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) = (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS03.c1) - q11LiteralS005G031082FS03.c0) = N3.frac (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-166505265846419778 : Int) * (-68440347437441254602585534906790907323745322325380432873688500000000 : Int) * (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) = (11395678244692490703777869783583897005347866155680975052635164978443822211153000000000 : Int) * 91065132923209889 * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS03.s1) = N3.frac (11395678244692490703777869783583897005347866155680975052635164978443822211153000000000) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (755190255634884763060088484810336073686775309862369 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((11395678244692490703777869783583897005347866155680975052635164978443822211153000000000 : Int) * 755190255634884763060088484810336073686775309862369 - (717074429427406445394441840117851176506022375000000 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) * (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) = (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 * 755190255634884763060088484810336073686775309862369 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS03.s1) - q11LiteralS005G031082FS03.s0) = N3.frac (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((3 : Nat) : Rat) + 1) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4 : Int) * (-68440347437441254602585534906790907323745322325380432873688500000000 : Int) * (68771501011703636831419268433428839906576472888021189403686289767041 : Int) = (-273761389749765018410342139627163629294981289301521731494754000000000 : Int) * 1 * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge66 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) = N3.frac (-273761389749765018410342139627163629294981289301521731494754000000000) (68771501011703636831419268433428839906576472888021189403686289767041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (68771501011703636831419268433428839906576472888021189403686289767041 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * 1 < (0 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge70 : q11LiteralS005G031082FS03.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (75615065021977096559412946735570437258743205472532909732826715236613261744930816 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * (16551953917 : Int) * (75615065021977096559412946735570437258743205472532909732826715236613261744930816 : Int) = (-111573176961696245574227265606483702995249389242208034226827446851228702550403 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G031082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-111573176961696245574227265606483702995249389242208034226827446851228702550403) (75615065021977096559412946735570437258743205472532909732826715236613261744930816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (75615065021977096559412946735570437258743205472532909732826715236613261744930816 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (37807532510988548279706473367785218629371602736266454866413357618306630872465408 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-338329701275 : Int) * 75615065021977096559412946735570437258743205472532909732826715236613261744930816 + (-111573176961696245574227265606483702995249389242208034226827446851228702550403 : Int) * 1099511627776) * (37807532510988548279706473367785218629371602736266454866413357618306630872465408 : Int) = (-11689507285242373986789697944483750166278533184694776785523102623773649786613839 : Int) * 1099511627776 * 75615065021977096559412946735570437258743205472532909732826715236613261744930816 := by decide +kernel
  have hBridge80 : (q11LiteralS005G031082FS03.v.lo + (q11LiteralS005G031082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-11689507285242373986789697944483750166278533184694776785523102623773649786613839) (37807532510988548279706473367785218629371602736266454866413357618306630872465408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (18903766255494274139853236683892609314685801368133227433206678809153315436232704 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * (4137988479 : Int) * (18903766255494274139853236683892609314685801368133227433206678809153315436232704 : Int) = (-27893294238738864927913221207846509901299875907335960845513127813728748079361 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G031082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-27893294238738864927913221207846509901299875907335960845513127813728748079361) (18903766255494274139853236683892609314685801368133227433206678809153315436232704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (18903766255494274139853236683892609314685801368133227433206678809153315436232704 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (75615065021977096559412946735570437258743205472532909732826715236613261744930816 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-338329701269 : Int) * 18903766255494274139853236683892609314685801368133227433206678809153315436232704 + (-27893294238738864927913221207846509901299875907335960845513127813728748079361 : Int) * 1099511627776) * (75615065021977096559412946735570437258743205472532909732826715236613261744930816 : Int) = (-23379014570065378181646599687203887058566443444337230542873303175528868124392473 : Int) * 1099511627776 * 18903766255494274139853236683892609314685801368133227433206678809153315436232704 := by decide +kernel
  have hBridge90 : (q11LiteralS005G031082FS03.v.hi + (q11LiteralS005G031082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-23379014570065378181646599687203887058566443444337230542873303175528868124392473) (75615065021977096559412946735570437258743205472532909732826715236613261744930816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (68771501011703636831419268433428839906576472888021189403686289767041 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-273761389749765018410342139627163629294981289301521731494754000000000 : Int) * 1 < (0 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge94 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (73842836935524508358801705796455505135491411594270419660963589098255138422784 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-273761389749765018410342139627163629294981289301521731494754000000000 : Int) * (16551953917 : Int) * (73842836935524508358801705796455505135491411594270419660963589098255138422784 : Int) = (-4425083893937487056940077823546867142098634277242219548510952866456462890625 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-4425083893937487056940077823546867142098634277242219548510952866456462890625) (73842836935524508358801705796455505135491411594270419660963589098255138422784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (73842836935524508358801705796455505135491411594270419660963589098255138422784 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (75615065021977096559412946735570437258743205472532909732826715236613261744930816 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((126713687219 : Int) * 73842836935524508358801705796455505135491411594270419660963589098255138422784 + (-4425083893937487056940077823546867142098634277242219548510952866456462890625 : Int) * 1099511627776) * (75615065021977096559412946735570437258743205472532909732826715236613261744930816 : Int) = (4183004561386169949474589720811310190106954866740917788267845911888015649148979 : Int) * 1099511627776 * 73842836935524508358801705796455505135491411594270419660963589098255138422784 := by decide +kernel
  have hBridge104 : (q11LiteralS005G031082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (4183004561386169949474589720811310190106954866740917788267845911888015649148979) (75615065021977096559412946735570437258743205472532909732826715236613261744930816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (18460709233881127089700426449113876283872852898567604915240897274563784605696 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-273761389749765018410342139627163629294981289301521731494754000000000 : Int) * (4137988479 : Int) * (18460709233881127089700426449113876283872852898567604915240897274563784605696 : Int) = (-1106270973417535487440643230688879349092245573877209845794358887635904296875 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 * 274877906944 := by decide +kernel
  have hBridge109 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-1106270973417535487440643230688879349092245573877209845794358887635904296875) (18460709233881127089700426449113876283872852898567604915240897274563784605696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (18460709233881127089700426449113876283872852898567604915240897274563784605696 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (18903766255494274139853236683892609314685801368133227433206678809153315436232704 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((31678421807 : Int) * 18460709233881127089700426449113876283872852898567604915240897274563784605696 + (-1106270973417535487440643230688879349092245573877209845794358887635904296875 : Int) * 274877906944) * (18903766255494274139853236683892609314685801368133227433206678809153315436232704 : Int) = (1045751140569718712082421867676106436408744513798771833390389587003986564263087 : Int) * 274877906944 * 18460709233881127089700426449113876283872852898567604915240897274563784605696 := by decide +kernel
  have hBridge114 : (q11LiteralS005G031082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (1045751140569718712082421867676106436408744513798771833390389587003986564263087) (18903766255494274139853236683892609314685801368133227433206678809153315436232704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (37807532510988548279706473367785218629371602736266454866413357618306630872465408 : Nat) := by decide +kernel
  have hInt116 : (-339952076465 : Int) * 37807532510988548279706473367785218629371602736266454866413357618306630872465408 ≤ (-11689507285242373986789697944483750166278533184694776785523102623773649786613839 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-11689507285242373986789697944483750166278533184694776785523102623773649786613839 : Int) * 1099511627776 < ((-339952076465 : Int) + 1) * 37807532510988548279706473367785218629371602736266454866413357618306630872465408 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G031082FS03.v.lo + (q11LiteralS005G031082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-339952076465) 1099511627776 := root129_rdn_cert (-339952076465 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (75615065021977096559412946735570437258743205472532909732826715236613261744930816 : Nat) := by decide +kernel
  have hInt120 : ((-339952076458 : Int) - 1) * 75615065021977096559412946735570437258743205472532909732826715236613261744930816 < (-23379014570065378181646599687203887058566443444337230542873303175528868124392473 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-23379014570065378181646599687203887058566443444337230542873303175528868124392473 : Int) * 1099511627776 ≤ (-339952076458 : Int) * 75615065021977096559412946735570437258743205472532909732826715236613261744930816 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G031082FS03.v.hi + (q11LiteralS005G031082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-339952076458) 1099511627776 := root129_rup_cert (-339952076458 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (75615065021977096559412946735570437258743205472532909732826715236613261744930816 : Nat) := by decide +kernel
  have hInt124 : (60824680279 : Int) * 75615065021977096559412946735570437258743205472532909732826715236613261744930816 ≤ (4183004561386169949474589720811310190106954866740917788267845911888015649148979 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (4183004561386169949474589720811310190106954866740917788267845911888015649148979 : Int) * 1099511627776 < ((60824680279 : Int) + 1) * 75615065021977096559412946735570437258743205472532909732826715236613261744930816 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G031082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (60824680279) 1099511627776 := root129_rdn_cert (60824680279 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (18903766255494274139853236683892609314685801368133227433206678809153315436232704 : Nat) := by decide +kernel
  have hInt128 : ((60824680293 : Int) - 1) * 18903766255494274139853236683892609314685801368133227433206678809153315436232704 < (1045751140569718712082421867676106436408744513798771833390389587003986564263087 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (1045751140569718712082421867676106436408744513798771833390389587003986564263087 : Int) * 1099511627776 ≤ (60824680293 : Int) * 18903766255494274139853236683892609314685801368133227433206678809153315436232704 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G031082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (60824680293) 1099511627776 := root129_rup_cert (60824680293 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 = (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge134 : q11LiteralS005G031082FS03.c1 = q11LiteralS005G031082FS04.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 = (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS03.c1) - q11LiteralS005G031082FS03.c0) = q11LiteralS005G031082FS04.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-68440347437441254602585534906790907323745322325380432873688500000000 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 = (-68440347437441254602585534906790907323745322325380432873688500000000 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge142 : q11LiteralS005G031082FS03.s1 = q11LiteralS005G031082FS04.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 = (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS03.s1) - q11LiteralS005G031082FS03.s0) = q11LiteralS005G031082FS04.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-339952076465 : Int) * 1099511627776 = (-339952076465 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G031082FS03.v.lo + (q11LiteralS005G031082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G031082FS04.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-339952076458 : Int) * 549755813888 = (-169976038229 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G031082FS03.v.hi + (q11LiteralS005G031082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G031082FS04.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (60824680279 : Int) * 1099511627776 = (60824680279 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G031082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G031082FS04.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (60824680293 : Int) * 1099511627776 = (60824680293 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G031082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G031082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G031082FS04.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G031082FS05 : FS := ⟨((3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Rat) / 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449), ((-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Rat) / 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161), ((5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Rat) / 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449), ((-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Rat) / 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161), ⟨((-341820406185 : Rat) / 1099511627776), ((-341820406177 : Rat) / 1099511627776)⟩, ⟨((44334364327 : Rat) / 1099511627776), ((44334364347 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G031082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 5 = q11LiteralS005G031082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 4 q11LiteralS005G031082FS04 q11LiteralS005G031082FS05
    q11LiteralS005G031082FS04_exact ?_
  have hBridge1 : q11LiteralS005G031082FS05.c0 = N3.frac (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G031082FS05.c1 = N3.frac (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G031082FS05.s0 = N3.frac (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G031082FS05.s1 = N3.frac (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G031082FS05.v.lo = N3.frac (-341820406185) (1099511627776) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G031082FS05.v.hi = N3.frac (-341820406177) (1099511627776) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G031082FS05.d.lo = N3.frac (44334364327) (1099511627776) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G031082FS05.d.hi = N3.frac (44334364347) (1099511627776) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G031082FS04.c0 = N3.frac (-6740785862574380775097663390049885612864190844774935596313710232959) (68771501011703636831419268433428839906576472888021189403686289767041) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G031082FS04.c1 = N3.frac (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G031082FS04.s0 = N3.frac (-68440347437441254602585534906790907323745322325380432873688500000000) (68771501011703636831419268433428839906576472888021189403686289767041) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G031082FS04.s1 = N3.frac (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G031082FS04.v.lo = N3.frac (-339952076465) (1099511627776) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G031082FS04.v.hi = N3.frac (-169976038229) (549755813888) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G031082FS04.d.lo = N3.frac (60824680279) (1099511627776) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G031082FS04.d.hi = N3.frac (60824680293) (1099511627776) := by simp only [q11LiteralS005G031082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-166505265846419778 : Int) * (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) = (-513979535365806096760519744843909198760416910156319795841049046098775652256463255336552340724555415678 : Int) * 91065132923209889 * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS04.c1) = N3.frac (-513979535365806096760519744843909198760416910156319795841049046098775652256463255336552340724555415678) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-513979535365806096760519744843909198760416910156319795841049046098775652256463255336552340724555415678 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 - (-6740785862574380775097663390049885612864190844774935596313710232959 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) * (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) = (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS04.c1) - q11LiteralS005G031082FS04.c0) = N3.frac (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-166505265846419778 : Int) * (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Int) * (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) = (-907300766203766377720929922714275158766381583701794054712900333301762885518862344987869615021250000000 : Int) * 91065132923209889 * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS04.s1) = N3.frac (-907300766203766377720929922714275158766381583701794054712900333301762885518862344987869615021250000000) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (68771501011703636831419268433428839906576472888021189403686289767041 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-907300766203766377720929922714275158766381583701794054712900333301762885518862344987869615021250000000 : Int) * 68771501011703636831419268433428839906576472888021189403686289767041 - (-68440347437441254602585534906790907323745322325380432873688500000000 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) * (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) = (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 * 68771501011703636831419268433428839906576472888021189403686289767041 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS04.s1) - q11LiteralS005G031082FS04.s0) = N3.frac (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((4 : Nat) : Rat) + 1) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5 : Int) * (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Int) * (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) = (27245407572894346969964569191244447862433315937820875860413747979511944409853125000000 : Int) * 1 * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 := by decide +kernel
  have hBridge66 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) = N3.frac (27245407572894346969964569191244447862433315937820875860413747979511944409853125000000) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 ≤ (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G031082FS04.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * (-3790498219 : Int) * (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 : Int) = (-11700762156096259278505665494733555068690719511200079098998464413556758921077211727896116807669 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G031082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-11700762156096259278505665494733555068690719511200079098998464413556758921077211727896116807669) (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-339952076465 : Int) * 6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 + (-11700762156096259278505665494733555068690719511200079098998464413556758921077211727896116807669 : Int) * 1099511627776) * (3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 : Int) = (-1070356915818150404713423636721547429343971490769807072866342364986864137928177056591142694880227 : Int) * 1099511627776 * 6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 := by decide +kernel
  have hBridge80 : (q11LiteralS005G031082FS04.v.lo + (q11LiteralS005G031082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-1070356915818150404713423636721547429343971490769807072866342364986864137928177056591142694880227) (3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * (-1895249109 : Int) * (3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 : Int) = (-5850381076504696364776433464496455534764761209922326950209909192985075207101525048229937138059 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G031082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-5850381076504696364776433464496455534764761209922326950209909192985075207101525048229937138059) (3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (26898031043841808534480248875553122754586187085098089074083006638431911498363332817864206843904 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-169976038229 : Int) * 3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 + (-5850381076504696364776433464496455534764761209922326950209909192985075207101525048229937138059 : Int) * 549755813888) * (26898031043841808534480248875553122754586187085098089074083006638431911498363332817864206843904 : Int) = (-8362163404645996647309290193512395690929414488895135308889714596830097471120010608528917363085 : Int) * 549755813888 * 3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 := by decide +kernel
  have hBridge90 : (q11LiteralS005G031082FS04.v.hi + (q11LiteralS005G031082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-8362163404645996647309290193512395690929414488895135308889714596830097471120010608528917363085) (26898031043841808534480248875553122754586187085098089074083006638431911498363332817864206843904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 ≤ (27245407572894346969964569191244447862433315937820875860413747979511944409853125000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (107592124175367234137920995502212491018344748340392356296332026553727645993453331271456827375616 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (27245407572894346969964569191244447862433315937820875860413747979511944409853125000000 : Int) * (-3790498219 : Int) * (107592124175367234137920995502212491018344748340392356296332026553727645993453331271456827375616 : Int) = (-1613651076265392732262792906445536719002997516696474135779975067491482402730863693188818359375 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-1613651076265392732262792906445536719002997516696474135779975067491482402730863693188818359375) (107592124175367234137920995502212491018344748340392356296332026553727645993453331271456827375616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (107592124175367234137920995502212491018344748340392356296332026553727645993453331271456827375616 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((60824680279 : Int) * 107592124175367234137920995502212491018344748340392356296332026553727645993453331271456827375616 + (-1613651076265392732262792906445536719002997516696474135779975067491482402730863693188818359375 : Int) * 1099511627776) * (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 : Int) = (277652197516181172210804370745175613737083874305061467340479422460564354292188228268724480017271 : Int) * 1099511627776 * 107592124175367234137920995502212491018344748340392356296332026553727645993453331271456827375616 := by decide +kernel
  have hBridge104 : (q11LiteralS005G031082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (277652197516181172210804370745175613737083874305061467340479422460564354292188228268724480017271) (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (53796062087683617068960497751106245509172374170196178148166013276863822996726665635728413687808 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (27245407572894346969964569191244447862433315937820875860413747979511944409853125000000 : Int) * (-1895249109 : Int) * (53796062087683617068960497751106245509172374170196178148166013276863822996726665635728413687808 : Int) = (-806825537919841619468159367519920162694901509422976787125761941086258795275494780892431640625 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 * 549755813888 := by decide +kernel
  have hBridge109 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-806825537919841619468159367519920162694901509422976787125761941086258795275494780892431640625) (53796062087683617068960497751106245509172374170196178148166013276863822996726665635728413687808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (53796062087683617068960497751106245509172374170196178148166013276863822996726665635728413687808 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((60824680293 : Int) * 53796062087683617068960497751106245509172374170196178148166013276863822996726665635728413687808 + (-806825537919841619468159367519920162694901509422976787125761941086258795275494780892431640625 : Int) * 1099511627776) * (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 : Int) = (277652197631104182117131088391502018550031672749702946194978592636251531757214644213470209575557 : Int) * 1099511627776 * 53796062087683617068960497751106245509172374170196178148166013276863822996726665635728413687808 := by decide +kernel
  have hBridge114 : (q11LiteralS005G031082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (277652197631104182117131088391502018550031672749702946194978592636251531757214644213470209575557) (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 : Nat) := by decide +kernel
  have hInt116 : (-341820406185 : Int) * 3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 ≤ (-1070356915818150404713423636721547429343971490769807072866342364986864137928177056591142694880227 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1070356915818150404713423636721547429343971490769807072866342364986864137928177056591142694880227 : Int) * 1099511627776 < ((-341820406185 : Int) + 1) * 3442947973611751492413471856070799712587031946892555401482624849719284671790506600686618476019712 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G031082FS04.v.lo + (q11LiteralS005G031082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-341820406185) 1099511627776 := root129_rdn_cert (-341820406185 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (26898031043841808534480248875553122754586187085098089074083006638431911498363332817864206843904 : Nat) := by decide +kernel
  have hInt120 : ((-341820406177 : Int) - 1) * 26898031043841808534480248875553122754586187085098089074083006638431911498363332817864206843904 < (-8362163404645996647309290193512395690929414488895135308889714596830097471120010608528917363085 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-8362163404645996647309290193512395690929414488895135308889714596830097471120010608528917363085 : Int) * 1099511627776 ≤ (-341820406177 : Int) * 26898031043841808534480248875553122754586187085098089074083006638431911498363332817864206843904 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G031082FS04.v.hi + (q11LiteralS005G031082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-341820406177) 1099511627776 := root129_rup_cert (-341820406177 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 : Nat) := by decide +kernel
  have hInt124 : (44334364327 : Int) * 6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 ≤ (277652197516181172210804370745175613737083874305061467340479422460564354292188228268724480017271 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (277652197516181172210804370745175613737083874305061467340479422460564354292188228268724480017271 : Int) * 1099511627776 < ((44334364327 : Int) + 1) * 6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G031082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (44334364327) 1099511627776 := root129_rdn_cert (44334364327 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 : Nat) := by decide +kernel
  have hInt128 : ((44334364347 : Int) - 1) * 6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 < (277652197631104182117131088391502018550031672749702946194978592636251531757214644213470209575557 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (277652197631104182117131088391502018550031672749702946194978592636251531757214644213470209575557 : Int) * 1099511627776 ≤ (44334364347 : Int) * 6885895947223502984826943712141599425174063893785110802965249699438569343581013201373236952039424 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G031082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (44334364347) 1099511627776 := root129_rup_cert (44334364347 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 = (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 := by decide +kernel
  have hBridge134 : q11LiteralS005G031082FS04.c1 = q11LiteralS005G031082FS05.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 = (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS04.c1) - q11LiteralS005G031082FS04.c0) = q11LiteralS005G031082FS05.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 = (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 := by decide +kernel
  have hBridge142 : q11LiteralS005G031082FS04.s1 = q11LiteralS005G031082FS05.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 = (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS04.s1) - q11LiteralS005G031082FS04.s0) = q11LiteralS005G031082FS05.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-341820406185 : Int) * 1099511627776 = (-341820406185 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G031082FS04.v.lo + (q11LiteralS005G031082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G031082FS05.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-341820406177 : Int) * 1099511627776 = (-341820406177 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G031082FS04.v.hi + (q11LiteralS005G031082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G031082FS05.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (44334364327 : Int) * 1099511627776 = (44334364327 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G031082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G031082FS05.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (44334364347 : Int) * 1099511627776 = (44334364347 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G031082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G031082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G031082FS05.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G031082FS06 : FS := ⟨((-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Rat) / 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161), ((50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Rat) / 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129), ((-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Rat) / 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161), ((11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000 : Rat) / 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129), ⟨((-10465412963 : Rat) / 34359738368), ((-334893214807 : Rat) / 1099511627776)⟩, ⟨((18789923977 : Rat) / 274877906944), ((75159695933 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G031082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 6 = q11LiteralS005G031082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 5 q11LiteralS005G031082FS05 q11LiteralS005G031082FS06
    q11LiteralS005G031082FS05_exact ?_
  have hBridge1 : q11LiteralS005G031082FS06.c0 = N3.frac (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G031082FS06.c1 = N3.frac (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G031082FS06.s0 = N3.frac (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G031082FS06.s1 = N3.frac (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G031082FS06.v.lo = N3.frac (-10465412963) (34359738368) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G031082FS06.v.hi = N3.frac (-334893214807) (1099511627776) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G031082FS06.d.lo = N3.frac (18789923977) (274877906944) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G031082FS06.d.hi = N3.frac (75159695933) (1099511627776) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge16 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) (549755813888) := hBridge15.trans hBridge14
  have hBridge17 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G031082FS05.c0 = N3.frac (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G031082FS05.c1 = N3.frac (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G031082FS05.s0 = N3.frac (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000) (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G031082FS05.s1 = N3.frac (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G031082FS05.v.lo = N3.frac (-341820406185) (1099511627776) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G031082FS05.v.hi = N3.frac (-341820406177) (1099511627776) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G031082FS05.d.lo = N3.frac (44334364327) (1099511627776) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G031082FS05.d.hi = N3.frac (44334364347) (1099511627776) := by simp only [q11LiteralS005G031082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-166505265846419778 : Int) * (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) = (76272591060952852696101350794260340562115956629730222055498744301395442771358269457863340895373777658210799378435239742 : Int) * 91065132923209889 * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS05.c1) = N3.frac (76272591060952852696101350794260340562115956629730222055498744301395442771358269457863340895373777658210799378435239742) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((76272591060952852696101350794260340562115956629730222055498744301395442771358269457863340895373777658210799378435239742 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 - (3086866548952798565740643999161197091355425198578646027586608506874161631436242531551 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) * (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) = (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS05.c1) - q11LiteralS005G031082FS05.c0) = N3.frac (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-166505265846419778 : Int) * (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Int) * (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) = (56567608833101935110130211048162353854143011731534198465108520293729086410795374078385679359520684472289134169500000000 : Int) * 91065132923209889 * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS05.s1) = N3.frac (56567608833101935110130211048162353854143011731534198465108520293729086410795374078385679359520684472289134169500000000) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((56567608833101935110130211048162353854143011731534198465108520293729086410795374078385679359520684472289134169500000000 : Int) * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 - (5449081514578869393992913838248889572486663187564175172082749595902388881970625000000 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) * (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) = (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 * 6262685880959455048311559687264525041586297351191306736805244963251033681063757468449 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS05.s1) - q11LiteralS005G031082FS05.s0) = N3.frac (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge59 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge60 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((5 : Nat) : Rat) + 1) = N3.frac (6) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6 : Int) * (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Int) * (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) = (-2038407922255568492874875297703214320971889357046804838024382202883800555572310691956330614076500000000 : Int) * 1 * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge66 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) = N3.frac (-2038407922255568492874875297703214320971889357046804838024382202883800555572310691956330614076500000000) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * 1 < (0 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge70 : q11LiteralS005G031082FS05.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * (-8624410377 : Int) * (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Int) = (3950662596061693693521141609903875132249219138245403652184402526016899652295970758357256762317450837842445845303 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G031082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (3950662596061693693521141609903875132249219138245403652184402526016899652295970758357256762317450837842445845303) (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-341820406185 : Int) * 627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 + (3950662596061693693521141609903875132249219138245403652184402526016899652295970758357256762317450837842445845303 : Int) * 1099511627776) * (313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 : Int) = (-95496863516331845511540366914544085218635144463056476825265306733224414003785596923991078227860676295929907785241 : Int) * 1099511627776 * 627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 := by decide +kernel
  have hBridge80 : (q11LiteralS005G031082FS05.v.lo + (q11LiteralS005G031082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-95496863516331845511540366914544085218635144463056476825265306733224414003785596923991078227860676295929907785241) (313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * (-4312205189 : Int) * (313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 : Int) = (1975331298259886422996270012886389825892342739703553647856422238238163348743322545165156596104152566602361776571 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G031082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (1975331298259886422996270012886389825892342739703553647856422238238163348743322545165156596104152566602361776571) (313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-341820406177 : Int) * 313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 + (1975331298259886422996270012886389825892342739703553647856422238238163348743322545165156596104152566602361776571 : Int) * 1099511627776) * (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Int) = (-190993727027643113292962274632219231768144203799945501727337430181957567353406815928462597160947082659395759525355 : Int) * 1099511627776 * 313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 := by decide +kernel
  have hBridge90 : (q11LiteralS005G031082FS05.v.hi + (q11LiteralS005G031082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-190993727027643113292962274632219231768144203799945501727337430181957567353406815928462597160947082659395759525355) (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-2038407922255568492874875297703214320971889357046804838024382202883800555572310691956330614076500000000 : Int) * 1 < (0 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge94 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2449472772380080335614920605921859933750368004146040734245767146681963629063762835480572126765892772761652166656 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-2038407922255568492874875297703214320971889357046804838024382202883800555572310691956330614076500000000 : Int) * (-8624410377 : Int) * (2449472772380080335614920605921859933750368004146040734245767146681963629063762835480572126765892772761652166656 : Int) = (68672134520546617796813769844111585375175669125821569217778461131113940768266412131157141323766206530626953125 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (68672134520546617796813769844111585375175669125821569217778461131113940768266412131157141323766206530626953125) (2449472772380080335614920605921859933750368004146040734245767146681963629063762835480572126765892772761652166656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (2449472772380080335614920605921859933750368004146040734245767146681963629063762835480572126765892772761652166656 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((44334364327 : Int) * 2449472772380080335614920605921859933750368004146040734245767146681963629063762835480572126765892772761652166656 + (68672134520546617796813769844111585375175669125821569217778461131113940768266412131157141323766206530626953125 : Int) * 1099511627776) * (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Int) = (42864500710112945541680409253516579745521837423699087684649200429075597763275401263887553583314031269955810140647 : Int) * 1099511627776 * 2449472772380080335614920605921859933750368004146040734245767146681963629063762835480572126765892772761652166656 := by decide +kernel
  have hBridge104 : (q11LiteralS005G031082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (42864500710112945541680409253516579745521837423699087684649200429075597763275401263887553583314031269955810140647) (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1224736386190040167807460302960929966875184002073020367122883573340981814531881417740286063382946386380826083328 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-2038407922255568492874875297703214320971889357046804838024382202883800555572310691956330614076500000000 : Int) * (-4312205189 : Int) * (1224736386190040167807460302960929966875184002073020367122883573340981814531881417740286063382946386380826083328 : Int) = (34336067264254574371562292134702033503414425033559006009371271264823341874140629025680739982110311495931640625 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 * 549755813888 := by decide +kernel
  have hBridge109 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (34336067264254574371562292134702033503414425033559006009371271264823341874140629025680739982110311495931640625) (1224736386190040167807460302960929966875184002073020367122883573340981814531881417740286063382946386380826083328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (1224736386190040167807460302960929966875184002073020367122883573340981814531881417740286063382946386380826083328 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((44334364347 : Int) * 1224736386190040167807460302960929966875184002073020367122883573340981814531881417740286063382946386380826083328 + (34336067264254574371562292134702033503414425033559006009371271264823341874140629025680739982110311495931640625 : Int) * 1099511627776) * (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Int) = (42864500723557599908053629698891540417201598707185347740857858602179563988593460788326121437478900976786755983867 : Int) * 1099511627776 * 1224736386190040167807460302960929966875184002073020367122883573340981814531881417740286063382946386380826083328 := by decide +kernel
  have hBridge114 : (q11LiteralS005G031082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (42864500723557599908053629698891540417201598707185347740857858602179563988593460788326121437478900976786755983867) (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 : Nat) := by decide +kernel
  have hInt116 : (-334893214816 : Int) * 313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 ≤ (-95496863516331845511540366914544085218635144463056476825265306733224414003785596923991078227860676295929907785241 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-95496863516331845511540366914544085218635144463056476825265306733224414003785596923991078227860676295929907785241 : Int) * 1099511627776 < ((-334893214816 : Int) + 1) * 313532514864650282958709837557998071520047104530693213983458194775291344520161642941513232226034274913491477331968 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G031082FS05.v.lo + (q11LiteralS005G031082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-334893214816) 1099511627776 := root129_rdn_cert (-334893214816 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Nat) := by decide +kernel
  have hInt120 : ((-334893214807 : Int) - 1) * 627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 < (-190993727027643113292962274632219231768144203799945501727337430181957567353406815928462597160947082659395759525355 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-190993727027643113292962274632219231768144203799945501727337430181957567353406815928462597160947082659395759525355 : Int) * 1099511627776 ≤ (-334893214807 : Int) * 627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G031082FS05.v.hi + (q11LiteralS005G031082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-334893214807) 1099511627776 := root129_rup_cert (-334893214807 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Nat) := by decide +kernel
  have hInt124 : (75159695908 : Int) * 627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 ≤ (42864500710112945541680409253516579745521837423699087684649200429075597763275401263887553583314031269955810140647 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (42864500710112945541680409253516579745521837423699087684649200429075597763275401263887553583314031269955810140647 : Int) * 1099511627776 < ((75159695908 : Int) + 1) * 627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G031082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (75159695908) 1099511627776 := root129_rdn_cert (75159695908 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 : Nat) := by decide +kernel
  have hInt128 : ((75159695933 : Int) - 1) * 627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 < (42864500723557599908053629698891540417201598707185347740857858602179563988593460788326121437478900976786755983867 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (42864500723557599908053629698891540417201598707185347740857858602179563988593460788326121437478900976786755983867 : Int) * 1099511627776 ≤ (75159695933 : Int) * 627065029729300565917419675115996143040094209061386427966916389550582689040323285883026464452068549826982954663936 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G031082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (75159695933) 1099511627776 := root129_rup_cert (75159695933 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 = (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge134 : q11LiteralS005G031082FS05.c1 = q11LiteralS005G031082FS06.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 = (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS05.c1) - q11LiteralS005G031082FS05.c0) = q11LiteralS005G031082FS06.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 = (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge142 : q11LiteralS005G031082FS05.s1 = q11LiteralS005G031082FS06.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 = (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS05.s1) - q11LiteralS005G031082FS05.s0) = q11LiteralS005G031082FS06.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-334893214816 : Int) * 34359738368 = (-10465412963 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G031082FS05.v.lo + (q11LiteralS005G031082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G031082FS06.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-334893214807 : Int) * 1099511627776 = (-334893214807 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G031082FS05.v.hi + (q11LiteralS005G031082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G031082FS06.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (75159695908 : Int) * 274877906944 = (18789923977 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G031082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G031082FS06.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (75159695933 : Int) * 1099511627776 = (75159695933 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G031082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G031082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G031082FS06.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G031082FS07 : FS := ⟨((50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Rat) / 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129), ((-4638642963312589066926757665314256820847878723792196020595387821905152701910040269090427696264171470642673254872005855122608809950104319 : Rat) / 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681), ((11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000 : Rat) / 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129), ((922683452871965516579443781055883093897006712407268373033280075041518772429797266831613553244252252365770859321902162313198543000000000 : Rat) / 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681), ⟨((-170364178893 : Rat) / 549755813888), ((-340728357775 : Rat) / 1099511627776)⟩, ⟨((32993709851 : Rat) / 549755813888), ((65987419729 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G031082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 7 = q11LiteralS005G031082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G031082C q11LiteralS005G031082S 6 q11LiteralS005G031082FS06 q11LiteralS005G031082FS07
    q11LiteralS005G031082FS06_exact ?_
  have hBridge1 : q11LiteralS005G031082FS07.c0 = N3.frac (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := by simp only [q11LiteralS005G031082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G031082FS07.c1 = N3.frac (-4638642963312589066926757665314256820847878723792196020595387821905152701910040269090427696264171470642673254872005855122608809950104319) (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681) := by simp only [q11LiteralS005G031082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G031082FS07.s0 = N3.frac (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := by simp only [q11LiteralS005G031082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G031082FS07.s1 = N3.frac (922683452871965516579443781055883093897006712407268373033280075041518772429797266831613553244252252365770859321902162313198543000000000) (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681) := by simp only [q11LiteralS005G031082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G031082FS07.v.lo = N3.frac (-170364178893) (549755813888) := by simp only [q11LiteralS005G031082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G031082FS07.v.hi = N3.frac (-340728357775) (1099511627776) := by simp only [q11LiteralS005G031082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G031082FS07.d.lo = N3.frac (32993709851) (549755813888) := by simp only [q11LiteralS005G031082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G031082FS07.d.hi = N3.frac (65987419729) (1099511627776) := by simp only [q11LiteralS005G031082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G031082C = N3.frac (-83252632923209889) (91065132923209889) := by simp only [q11LiteralS005G031082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G031082S = N3.frac (36903354125000000) (91065132923209889) := by simp only [q11LiteralS005G031082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G031082FS06.c0 = N3.frac (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G031082FS06.c1 = N3.frac (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G031082FS06.s0 = N3.frac (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000) (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G031082FS06.s1 = N3.frac (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G031082FS06.v.lo = N3.frac (-10465412963) (34359738368) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G031082FS06.v.hi = N3.frac (-334893214807) (1099511627776) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G031082FS06.d.lo = N3.frac (18789923977) (274877906944) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G031082FS06.d.hi = N3.frac (75159695933) (1099511627776) := by simp only [q11LiteralS005G031082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-166505265846419778 : Int) * (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Int) * (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) = (-8437428526472046475575315017349865419304661886398996316832704120542752942281926325910368785012303748359306012072866057026467619900208638 : Int) * 91065132923209889 * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS06.c1) = N3.frac (-8437428526472046475575315017349865419304661886398996316832704120542752942281926325910368785012303748359306012072866057026467619900208638) (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-8437428526472046475575315017349865419304661886398996316832704120542752942281926325910368785012303748359306012072866057026467619900208638 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 - (-458079152471398415868904519535466341161703643528441950459427045190674331973056429890854295362277707839 : Int) * 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681) * (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) = (-4638642963312589066926757665314256820847878723792196020595387821905152701910040269090427696264171470642673254872005855122608809950104319 : Int) * 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS06.c1) - q11LiteralS005G031082FS06.c0) = N3.frac (-4638642963312589066926757665314256820847878723792196020595387821905152701910040269090427696264171470642673254872005855122608809950104319) (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-83252632923209889 : Int) * (91065132923209889 : Int) = (-166505265846419778 : Int) * 1 * 91065132923209889 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G031082C) = N3.frac (-166505265846419778) (91065132923209889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-166505265846419778 : Int) * (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000 : Int) * (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) = (-1894687935572308111041817815932070273786423479899115583297074080307945175729419741781285187490518490292317346116358715951902549750000000 : Int) * 91065132923209889 * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS06.s1) = N3.frac (-1894687935572308111041817815932070273786423479899115583297074080307945175729419741781285187490518490292317346116358715951902549750000000) (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1894687935572308111041817815932070273786423479899115583297074080307945175729419741781285187490518490292317346116358715951902549750000000 : Int) * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 - (-339734653709261415479145882950535720161981559507800806337397033813966759262051781992721769012750000000 : Int) * 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681) * (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) = (922683452871965516579443781055883093897006712407268373033280075041518772429797266831613553244252252365770859321902162313198543000000000 : Int) * 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 * 570312322205882597625004268698827348125718534958092666753979201121712948443312858110426954637722292161 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS06.s1) - q11LiteralS005G031082FS06.s0) = N3.frac (922683452871965516579443781055883093897006712407268373033280075041518772429797266831613553244252252365770859321902162313198543000000000) (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge59 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hBridge60 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((6 : Nat) : Rat) + 1) = N3.frac (7) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7 : Int) * (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000 : Int) * (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) = (79654030649333580162036317246956174295141646942339689976710222175134971295337229538256859634602039720180631192125000000 : Int) * 1 * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 := by decide +kernel
  have hBridge66 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) = N3.frac (79654030649333580162036317246956174295141646942339689976710222175134971295337229538256859634602039720180631192125000000) (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 ≤ (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G031082FS06.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Int) * (-5980455295 : Int) * (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Int) = (-303051461170402314472836241424670751506829163529429894767483148302918692104116104411318493224082306766704997918379119164819166945 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G031082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-303051461170402314472836241424670751506829163529429894767483148302918692104116104411318493224082306766704997918379119164819166945) (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-10465412963 : Int) * 57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 + (-303051461170402314472836241424670751506829163529429894767483148302918692104116104411318493224082306766704997918379119164819166945 : Int) * 34359738368) * (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Int) = (-17695920600903080829211507329713732337131733256458672715565646758008249919401265512106512905176111317440574484839433108733785958209 : Int) * 34359738368 * 57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 := by decide +kernel
  have hBridge80 : (q11LiteralS005G031082FS06.v.lo + (q11LiteralS005G031082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-17695920600903080829211507329713732337131733256458672715565646758008249919401265512106512905176111317440574484839433108733785958209) (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (28551880141897658397556899661046752753845960890542124231460545498415304461823098792924959414502529696949715817190625129868193431552 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Int) * (-2990227647 : Int) * (28551880141897658397556899661046752753845960890542124231460545498415304461823098792924959414502529696949715817190625129868193431552 : Int) = (-151525730559864335353996348134497199519319786854386204300190951709469906491928484168806618955092963352272072099589984737800773537 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G031082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-151525730559864335353996348134497199519319786854386204300190951709469906491928484168806618955092963352272072099589984737800773537) (28551880141897658397556899661046752753845960890542124231460545498415304461823098792924959414502529696949715817190625129868193431552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (28551880141897658397556899661046752753845960890542124231460545498415304461823098792924959414502529696949715817190625129868193431552 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-334893214807 : Int) * 28551880141897658397556899661046752753845960890542124231460545498415304461823098792924959414502529696949715817190625129868193431552 + (-151525730559864335353996348134497199519319786854386204300190951709469906491928484168806618955092963352272072099589984737800773537 : Int) * 1099511627776) * (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Int) = (-17695920600384987078581854934083814909693237349547773496131516904293492738271480179404944750792182947818833729882080993747526917177 : Int) * 1099511627776 * 28551880141897658397556899661046752753845960890542124231460545498415304461823098792924959414502529696949715817190625129868193431552 := by decide +kernel
  have hBridge90 : (q11LiteralS005G031082FS06.v.hi + (q11LiteralS005G031082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-17695920600384987078581854934083814909693237349547773496131516904293492738271480179404944750792182947818833729882080993747526917177) (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 ≤ (79654030649333580162036317246956174295141646942339689976710222175134971295337229538256859634602039720180631192125000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (892246254434301824923653114407711023557686277829441382233142046825478264431971837278904981703204053029678619287207035308381044736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (79654030649333580162036317246956174295141646942339689976710222175134971295337229538256859634602039720180631192125000000 : Int) * (-5980455295 : Int) * (892246254434301824923653114407711023557686277829441382233142046825478264431971837278904981703204053029678619287207035308381044736 : Int) = (-7443240146326551526583703929091544924942543050489624353279298045123630569107383487542166269872305213474290221396658102373046875 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-7443240146326551526583703929091544924942543050489624353279298045123630569107383487542166269872305213474290221396658102373046875) (892246254434301824923653114407711023557686277829441382233142046825478264431971837278904981703204053029678619287207035308381044736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (892246254434301824923653114407711023557686277829441382233142046825478264431971837278904981703204053029678619287207035308381044736 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (14275940070948829198778449830523376376922980445271062115730272749207652230911549396462479707251264848474857908595312564934096715776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((18789923977 : Int) * 892246254434301824923653114407711023557686277829441382233142046825478264431971837278904981703204053029678619287207035308381044736 + (-7443240146326551526583703929091544924942543050489624353279298045123630569107383487542166269872305213474290221396658102373046875 : Int) * 274877906944) * (14275940070948829198778449830523376376922980445271062115730272749207652230911549396462479707251264848474857908595312564934096715776 : Int) = (856773521359994521913299647741514529037419090818852610415797359333593418052892712366517015546772456175751621994156528877056703033 : Int) * 274877906944 * 892246254434301824923653114407711023557686277829441382233142046825478264431971837278904981703204053029678619287207035308381044736 := by decide +kernel
  have hBridge104 : (q11LiteralS005G031082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (856773521359994521913299647741514529037419090818852610415797359333593418052892712366517015546772456175751621994156528877056703033) (14275940070948829198778449830523376376922980445271062115730272749207652230911549396462479707251264848474857908595312564934096715776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (446123127217150912461826557203855511778843138914720691116571023412739132215985918639452490851602026514839309643603517654190522368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (79654030649333580162036317246956174295141646942339689976710222175134971295337229538256859634602039720180631192125000000 : Int) * (-2990227647 : Int) * (446123127217150912461826557203855511778843138914720691116571023412739132215985918639452490851602026514839309643603517654190522368 : Int) = (-3721620072540978648843933369529863733979426413564018059902620194618766673810449780526261029168520890841816675384417869998046875 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 * 549755813888 := by decide +kernel
  have hBridge109 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-3721620072540978648843933369529863733979426413564018059902620194618766673810449780526261029168520890841816675384417869998046875) (446123127217150912461826557203855511778843138914720691116571023412739132215985918639452490851602026514839309643603517654190522368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (446123127217150912461826557203855511778843138914720691116571023412739132215985918639452490851602026514839309643603517654190522368 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((75159695933 : Int) * 446123127217150912461826557203855511778843138914720691116571023412739132215985918639452490851602026514839309643603517654190522368 + (-3721620072540978648843933369529863733979426413564018059902620194618766673810449780526261029168520890841816675384417869998046875 : Int) * 1099511627776) * (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Int) = (3427094086818021304038112311334319641647483418376779125458386374063245844413167478061024455808768877558663808913898316969911315357 : Int) * 1099511627776 * 446123127217150912461826557203855511778843138914720691116571023412739132215985918639452490851602026514839309643603517654190522368 := by decide +kernel
  have hBridge114 : (q11LiteralS005G031082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (3427094086818021304038112311334319641647483418376779125458386374063245844413167478061024455808768877558663808913898316969911315357) (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Nat) := by decide +kernel
  have hInt116 : (-340728357786 : Int) * 57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 ≤ (-17695920600903080829211507329713732337131733256458672715565646758008249919401265512106512905176111317440574484839433108733785958209 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-17695920600903080829211507329713732337131733256458672715565646758008249919401265512106512905176111317440574484839433108733785958209 : Int) * 1099511627776 < ((-340728357786 : Int) + 1) * 57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G031082FS06.v.lo + (q11LiteralS005G031082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-340728357786) 1099511627776 := root129_rdn_cert (-340728357786 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Nat) := by decide +kernel
  have hInt120 : ((-340728357775 : Int) - 1) * 57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 < (-17695920600384987078581854934083814909693237349547773496131516904293492738271480179404944750792182947818833729882080993747526917177 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-17695920600384987078581854934083814909693237349547773496131516904293492738271480179404944750792182947818833729882080993747526917177 : Int) * 1099511627776 ≤ (-340728357775 : Int) * 57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G031082FS06.v.hi + (q11LiteralS005G031082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-340728357775) 1099511627776 := root129_rup_cert (-340728357775 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (14275940070948829198778449830523376376922980445271062115730272749207652230911549396462479707251264848474857908595312564934096715776 : Nat) := by decide +kernel
  have hInt124 : (65987419702 : Int) * 14275940070948829198778449830523376376922980445271062115730272749207652230911549396462479707251264848474857908595312564934096715776 ≤ (856773521359994521913299647741514529037419090818852610415797359333593418052892712366517015546772456175751621994156528877056703033 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (856773521359994521913299647741514529037419090818852610415797359333593418052892712366517015546772456175751621994156528877056703033 : Int) * 1099511627776 < ((65987419702 : Int) + 1) * 14275940070948829198778449830523376376922980445271062115730272749207652230911549396462479707251264848474857908595312564934096715776 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G031082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (65987419702) 1099511627776 := root129_rdn_cert (65987419702 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 : Nat) := by decide +kernel
  have hInt128 : ((65987419729 : Int) - 1) * 57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 < (3427094086818021304038112311334319641647483418376779125458386374063245844413167478061024455808768877558663808913898316969911315357 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (3427094086818021304038112311334319641647483418376779125458386374063245844413167478061024455808768877558663808913898316969911315357 : Int) * 1099511627776 ≤ (65987419729 : Int) * 57103760283795316795113799322093505507691921781084248462921090996830608923646197585849918829005059393899431634381250259736386863104 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G031082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (65987419729) 1099511627776 := root129_rup_cert (65987419729 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 = (50673643764843545155676352468189589820657486167101244883978879120259136073705255313896380062160853719199149689217619871 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 := by decide +kernel
  have hBridge134 : q11LiteralS005G031082FS06.c1 = q11LiteralS005G031082FS07.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-4638642963312589066926757665314256820847878723792196020595387821905152701910040269090427696264171470642673254872005855122608809950104319 : Int) * 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 = (-4638642963312589066926757665314256820847878723792196020595387821905152701910040269090427696264171470642673254872005855122608809950104319 : Int) * 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS06.c1) - q11LiteralS005G031082FS06.c0) = q11LiteralS005G031082FS07.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 = (11379147235619082880290902463850882042163092420334241425244317453590710185048175648322408519228862817168661598875000000 : Int) * 51935567429423205608249008330034035232249081474114289870086478001058466291984766563336887728842211248683662810782380129 := by decide +kernel
  have hBridge142 : q11LiteralS005G031082FS06.s1 = q11LiteralS005G031082FS07.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (922683452871965516579443781055883093897006712407268373033280075041518772429797266831613553244252252365770859321902162313198543000000000 : Int) * 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 = (922683452871965516579443781055883093897006712407268373033280075041518772429797266831613553244252252365770859321902162313198543000000000 : Int) * 4729519351402754344248149216059393447648210294305736118174697894857847148355271857012957970125355764283142525519184209377391190049895681 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G031082C) * q11LiteralS005G031082FS06.s1) - q11LiteralS005G031082FS06.s0) = q11LiteralS005G031082FS07.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-340728357786 : Int) * 549755813888 = (-170364178893 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G031082FS06.v.lo + (q11LiteralS005G031082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G031082FS07.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-340728357775 : Int) * 1099511627776 = (-340728357775 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G031082FS06.v.hi + (q11LiteralS005G031082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G031082FS07.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (65987419702 : Int) * 549755813888 = (32993709851 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G031082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G031082FS07.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (65987419729 : Int) * 1099511627776 = (65987419729 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G031082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G031082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G031082FS07.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩

end Li2Lean.P0.Q11Data
end
