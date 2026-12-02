/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G022.LiteralCoordinates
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

def q11LiteralS005G022082FS00 : FS := ⟨((1 : Rat) / 1), ((-235410070178863769 : Rat) / 360410070178863769), ((0 : Rat) / 1), ((272905693500000000 : Rat) / 360410070178863769), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralS005G022082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 0 = q11LiteralS005G022082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S q11LiteralS005G022082FS00 ?_
  have hBridge1 : q11LiteralS005G022082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G022082FS00.c1 = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G022082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G022082FS00.s1 = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G022082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G022082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G022082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G022082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G022082C = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G022082S = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge17 : (1 : Rat) = q11LiteralS005G022082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInt14 hInt15 hInt16
  have hInt18 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (-235410070178863769 : Int) * 360410070178863769 = (-235410070178863769 : Int) * 360410070178863769 := by decide +kernel
  have hBridge21 : q11LiteralS005G022082C = q11LiteralS005G022082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : (0 : Rat) = q11LiteralS005G022082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (272905693500000000 : Int) * 360410070178863769 = (272905693500000000 : Int) * 360410070178863769 := by decide +kernel
  have hBridge29 : q11LiteralS005G022082S = q11LiteralS005G022082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInt26 hInt27 hInt28
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge33 : (0 : Rat) = q11LiteralS005G022082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInt30 hInt31 hInt32
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge37 : (0 : Rat) = q11LiteralS005G022082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInt34 hInt35 hInt36
  have hInt38 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge41 : (0 : Rat) = q11LiteralS005G022082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInt38 hInt39 hInt40
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge45 : (0 : Rat) = q11LiteralS005G022082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInt42 hInt43 hInt44
  simp only [q11FSFields081, pt]
  exact ⟨hBridge17, hBridge21, hBridge25, hBridge29, hBridge33, hBridge37, hBridge41, hBridge45⟩
def q11LiteralS005G022082FS01 : FS := ⟨((-235410070178863769 : Rat) / 360410070178863769), ((-19059616403098377456500092139114639 : Rat) / 129895418686333507043499907860885361), ((272905693500000000 : Rat) / 360410070178863769), ((-128489496918092971841937603000000000 : Rat) / 129895418686333507043499907860885361), ⟨((-307542642907 : Rat) / 1099511627776), ((-307542642905 : Rat) / 1099511627776)⟩, ⟨((178263695727 : Rat) / 549755813888), ((11141480983 : Rat) / 34359738368)⟩⟩
theorem q11LiteralS005G022082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 1 = q11LiteralS005G022082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 0 q11LiteralS005G022082FS00 q11LiteralS005G022082FS01
    q11LiteralS005G022082FS00_exact ?_
  have hBridge1 : q11LiteralS005G022082FS01.c0 = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G022082FS01.c1 = N3.frac (-19059616403098377456500092139114639) (129895418686333507043499907860885361) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G022082FS01.s0 = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G022082FS01.s1 = N3.frac (-128489496918092971841937603000000000) (129895418686333507043499907860885361) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G022082FS01.v.lo = N3.frac (-307542642907) (1099511627776) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G022082FS01.v.hi = N3.frac (-307542642905) (1099511627776) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G022082FS01.d.lo = N3.frac (178263695727) (549755813888) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G022082FS01.d.hi = N3.frac (11141480983) (34359738368) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G022082C = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G022082S = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G022082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G022082FS00.c1 = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G022082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G022082FS00.s1 = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G022082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G022082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G022082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G022082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G022082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-470820140357727538 : Int) * (-235410070178863769 : Int) * (129895418686333507043499907860885361 : Int) = (110835802283235129586999815721770722 : Int) * 360410070178863769 * 360410070178863769 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS00.c1) = N3.frac (110835802283235129586999815721770722) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((110835802283235129586999815721770722 : Int) * 1 - (1 : Int) * 129895418686333507043499907860885361) * (129895418686333507043499907860885361 : Int) = (-19059616403098377456500092139114639 : Int) * 129895418686333507043499907860885361 * 1 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS00.c1) - q11LiteralS005G022082FS00.c0) = N3.frac (-19059616403098377456500092139114639) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-470820140357727538 : Int) * (272905693500000000 : Int) * (129895418686333507043499907860885361 : Int) = (-128489496918092971841937603000000000 : Int) * 360410070178863769 * 360410070178863769 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS00.s1) = N3.frac (-128489496918092971841937603000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-128489496918092971841937603000000000 : Int) * 1 - (0 : Int) * 129895418686333507043499907860885361) * (129895418686333507043499907860885361 : Int) = (-128489496918092971841937603000000000 : Int) * 129895418686333507043499907860885361 * 1 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS00.s1) - q11LiteralS005G022082FS00.s0) = N3.frac (-128489496918092971841937603000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((0 : Nat) : Rat) + 1) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) * (272905693500000000 : Int) * (360410070178863769 : Int) = (272905693500000000 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge66 : ((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) = N3.frac (272905693500000000) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-235410070178863769 : Int) * 1 < (0 : Int) * 360410070178863769 := by decide +kernel
  have hBridge70 : q11LiteralS005G022082FS00.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (396275062929224898123340447744 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-235410070178863769 : Int) * (470844197229 : Int) * (396275062929224898123340447744 : Int) = (-110841465512989663758158296101 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G022082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-110841465512989663758158296101) (396275062929224898123340447744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (396275062929224898123340447744 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (396275062929224898123340447744 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((0 : Int) * 396275062929224898123340447744 + (-110841465512989663758158296101 : Int) * 1) * (396275062929224898123340447744 : Int) = (-110841465512989663758158296101 : Int) * 1 * 396275062929224898123340447744 := by decide +kernel
  have hBridge80 : (q11LiteralS005G022082FS00.v.lo + (q11LiteralS005G022082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-110841465512989663758158296101) (396275062929224898123340447744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (396275062929224898123340447744 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-235410070178863769 : Int) * (470844197227 : Int) * (396275062929224898123340447744 : Int) = (-110841465512518843617800568563 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G022082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-110841465512518843617800568563) (396275062929224898123340447744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (396275062929224898123340447744 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (396275062929224898123340447744 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((0 : Int) * 396275062929224898123340447744 + (-110841465512518843617800568563 : Int) * 1) * (396275062929224898123340447744 : Int) = (-110841465512518843617800568563 : Int) * 1 * 396275062929224898123340447744 := by decide +kernel
  have hBridge90 : (q11LiteralS005G022082FS00.v.hi + (q11LiteralS005G022082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-110841465512518843617800568563) (396275062929224898123340447744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 360410070178863769 ≤ (272905693500000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (272905693500000000 : Int) * (470844197227 : Int) * (1547949464567284758294298624 : Int) = (501937742869864109080078125 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (501937742869864109080078125) (1547949464567284758294298624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((0 : Int) * 1547949464567284758294298624 + (501937742869864109080078125 : Int) * 1) * (1547949464567284758294298624 : Int) = (501937742869864109080078125 : Int) * 1 * 1547949464567284758294298624 := by decide +kernel
  have hBridge104 : (q11LiteralS005G022082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (501937742869864109080078125) (1547949464567284758294298624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (272905693500000000 : Int) * (470844197229 : Int) * (1547949464567284758294298624 : Int) = (501937742871996184810546875 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (501937742871996184810546875) (1547949464567284758294298624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1547949464567284758294298624 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((0 : Int) * 1547949464567284758294298624 + (501937742871996184810546875 : Int) * 1) * (1547949464567284758294298624 : Int) = (501937742871996184810546875 : Int) * 1 * 1547949464567284758294298624 := by decide +kernel
  have hBridge114 : (q11LiteralS005G022082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (501937742871996184810546875) (1547949464567284758294298624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (396275062929224898123340447744 : Nat) := by decide +kernel
  have hInt116 : (-307542642907 : Int) * 396275062929224898123340447744 ≤ (-110841465512989663758158296101 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-110841465512989663758158296101 : Int) * 1099511627776 < ((-307542642907 : Int) + 1) * 396275062929224898123340447744 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G022082FS00.v.lo + (q11LiteralS005G022082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-307542642907) 1099511627776 := root129_rdn_cert (-307542642907 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (396275062929224898123340447744 : Nat) := by decide +kernel
  have hInt120 : ((-307542642905 : Int) - 1) * 396275062929224898123340447744 < (-110841465512518843617800568563 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-110841465512518843617800568563 : Int) * 1099511627776 ≤ (-307542642905 : Int) * 396275062929224898123340447744 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G022082FS00.v.hi + (q11LiteralS005G022082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-307542642905) 1099511627776 := root129_rup_cert (-307542642905 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1547949464567284758294298624 : Nat) := by decide +kernel
  have hInt124 : (356527391454 : Int) * 1547949464567284758294298624 ≤ (501937742869864109080078125 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (501937742869864109080078125 : Int) * 1099511627776 < ((356527391454 : Int) + 1) * 1547949464567284758294298624 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G022082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (356527391454) 1099511627776 := root129_rdn_cert (356527391454 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (1547949464567284758294298624 : Nat) := by decide +kernel
  have hInt128 : ((356527391456 : Int) - 1) * 1547949464567284758294298624 < (501937742871996184810546875 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (501937742871996184810546875 : Int) * 1099511627776 ≤ (356527391456 : Int) * 1547949464567284758294298624 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G022082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (356527391456) 1099511627776 := root129_rup_cert (356527391456 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-235410070178863769 : Int) * 360410070178863769 = (-235410070178863769 : Int) * 360410070178863769 := by decide +kernel
  have hBridge134 : q11LiteralS005G022082FS00.c1 = q11LiteralS005G022082FS01.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-19059616403098377456500092139114639 : Int) * 129895418686333507043499907860885361 = (-19059616403098377456500092139114639 : Int) * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS00.c1) - q11LiteralS005G022082FS00.c0) = q11LiteralS005G022082FS01.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (272905693500000000 : Int) * 360410070178863769 = (272905693500000000 : Int) * 360410070178863769 := by decide +kernel
  have hBridge142 : q11LiteralS005G022082FS00.s1 = q11LiteralS005G022082FS01.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-128489496918092971841937603000000000 : Int) * 129895418686333507043499907860885361 = (-128489496918092971841937603000000000 : Int) * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS00.s1) - q11LiteralS005G022082FS00.s0) = q11LiteralS005G022082FS01.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-307542642907 : Int) * 1099511627776 = (-307542642907 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G022082FS00.v.lo + (q11LiteralS005G022082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G022082FS01.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-307542642905 : Int) * 1099511627776 = (-307542642905 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G022082FS00.v.hi + (q11LiteralS005G022082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G022082FS01.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (356527391454 : Int) * 549755813888 = (178263695727 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G022082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G022082FS01.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (356527391456 : Int) * 34359738368 = (11141480983 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G022082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G022082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G022082FS01.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G022082FS02 : FS := ⟨((-19059616403098377456500092139114639 : Rat) / 129895418686333507043499907860885361), ((39552340898933887257473461645572347433864046654614391 : Rat) / 46815616964654351478963934697923683691135953345385609), ((-128489496918092971841937603000000000 : Rat) / 129895418686333507043499907860885361), ((25046243654403628215011629565883062903108560500000000 : Rat) / 46815616964654351478963934697923683691135953345385609), ⟨((-166047052473 : Rat) / 549755813888), ((-332094104943 : Rat) / 1099511627776)⟩, ⟨((12751182821 : Rat) / 549755813888), ((25502365647 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G022082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 2 = q11LiteralS005G022082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 1 q11LiteralS005G022082FS01 q11LiteralS005G022082FS02
    q11LiteralS005G022082FS01_exact ?_
  have hBridge1 : q11LiteralS005G022082FS02.c0 = N3.frac (-19059616403098377456500092139114639) (129895418686333507043499907860885361) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G022082FS02.c1 = N3.frac (39552340898933887257473461645572347433864046654614391) (46815616964654351478963934697923683691135953345385609) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G022082FS02.s0 = N3.frac (-128489496918092971841937603000000000) (129895418686333507043499907860885361) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G022082FS02.s1 = N3.frac (25046243654403628215011629565883062903108560500000000) (46815616964654351478963934697923683691135953345385609) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G022082FS02.v.lo = N3.frac (-166047052473) (549755813888) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G022082FS02.v.hi = N3.frac (-332094104943) (1099511627776) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G022082FS02.d.lo = N3.frac (12751182821) (549755813888) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G022082FS02.d.hi = N3.frac (25502365647) (1099511627776) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G022082C = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G022082S = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) (137438953472) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge16 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) (137438953472) := hBridge15.trans hBridge14
  have hBridge17 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G022082FS01.c0 = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G022082FS01.c1 = N3.frac (-19059616403098377456500092139114639) (129895418686333507043499907860885361) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G022082FS01.s0 = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G022082FS01.s1 = N3.frac (-128489496918092971841937603000000000) (129895418686333507043499907860885361) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G022082FS01.v.lo = N3.frac (-307542642907) (1099511627776) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G022082FS01.v.hi = N3.frac (-307542642905) (1099511627776) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G022082FS01.d.lo = N3.frac (178263695727) (549755813888) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G022082FS01.d.hi = N3.frac (11141480983) (34359738368) := by simp only [q11LiteralS005G022082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-470820140357727538 : Int) * (-19059616403098377456500092139114639 : Int) * (46815616964654351478963934697923683691135953345385609 : Int) = (8973651270071224158947015430259333867728093309228782 : Int) * 360410070178863769 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS01.c1) = N3.frac (8973651270071224158947015430259333867728093309228782) (46815616964654351478963934697923683691135953345385609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((8973651270071224158947015430259333867728093309228782 : Int) * 360410070178863769 - (-235410070178863769 : Int) * 46815616964654351478963934697923683691135953345385609) * (46815616964654351478963934697923683691135953345385609 : Int) = (39552340898933887257473461645572347433864046654614391 : Int) * 46815616964654351478963934697923683691135953345385609 * 360410070178863769 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS01.c1) - q11LiteralS005G022082FS01.c0) = N3.frac (39552340898933887257473461645572347433864046654614391) (46815616964654351478963934697923683691135953345385609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-470820140357727538 : Int) * (-128489496918092971841937603000000000 : Int) * (46815616964654351478963934697923683691135953345385609 : Int) = (60495442973470332927005106587844083870811414000000000 : Int) * 360410070178863769 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS01.s1) = N3.frac (60495442973470332927005106587844083870811414000000000) (46815616964654351478963934697923683691135953345385609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((60495442973470332927005106587844083870811414000000000 : Int) * 360410070178863769 - (272905693500000000 : Int) * 46815616964654351478963934697923683691135953345385609) * (46815616964654351478963934697923683691135953345385609 : Int) = (25046243654403628215011629565883062903108560500000000 : Int) * 46815616964654351478963934697923683691135953345385609 * 360410070178863769 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS01.s1) - q11LiteralS005G022082FS01.s0) = N3.frac (25046243654403628215011629565883062903108560500000000) (46815616964654351478963934697923683691135953345385609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((1 : Nat) : Rat) + 1) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2 : Int) * (-128489496918092971841937603000000000 : Int) * (129895418686333507043499907860885361 : Int) = (-256978993836185943683875206000000000 : Int) * 1 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge66 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) = N3.frac (-256978993836185943683875206000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (129895418686333507043499907860885361 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-19059616403098377456500092139114639 : Int) * 1 < (0 : Int) * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge70 : q11LiteralS005G022082FS01.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (142821523240455601894609344932228081433639387136 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-19059616403098377456500092139114639 : Int) * (167323537545 : Int) * (142821523240455601894609344932228081433639387136 : Int) = (-3189122440817129214671274771335107661775621255 : Int) * 129895418686333507043499907860885361 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G022082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-3189122440817129214671274771335107661775621255) (142821523240455601894609344932228081433639387136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (142821523240455601894609344932228081433639387136 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (71410761620227800947304672466114040716819693568 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-307542642907 : Int) * 142821523240455601894609344932228081433639387136 + (-3189122440817129214671274771335107661775621255 : Int) * 1099511627776) * (71410761620227800947304672466114040716819693568 : Int) = (-21568751402561725006229668125041388236331202841 : Int) * 1099511627776 * 142821523240455601894609344932228081433639387136 := by decide +kernel
  have hBridge80 : (q11LiteralS005G022082FS01.v.lo + (q11LiteralS005G022082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-21568751402561725006229668125041388236331202841) (71410761620227800947304672466114040716819693568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (17852690405056950236826168116528510179204923392 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-19059616403098377456500092139114639 : Int) * (20915442193 : Int) * (17852690405056950236826168116528510179204923392 : Int) = (-398640305099758699783522049234825946204563327 : Int) * 129895418686333507043499907860885361 * 137438953472 := by decide +kernel
  have hBridge85 : (q11LiteralS005G022082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-398640305099758699783522049234825946204563327) (17852690405056950236826168116528510179204923392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (17852690405056950236826168116528510179204923392 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (142821523240455601894609344932228081433639387136 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-307542642905 : Int) * 17852690405056950236826168116528510179204923392 + (-398640305099758699783522049234825946204563327 : Int) * 1099511627776) * (142821523240455601894609344932228081433639387136 : Int) = (-43137502804844599558683570858539276564801520321 : Int) * 1099511627776 * 17852690405056950236826168116528510179204923392 := by decide +kernel
  have hBridge90 : (q11LiteralS005G022082FS01.v.hi + (q11LiteralS005G022082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-43137502804844599558683570858539276564801520321) (142821523240455601894609344932228081433639387136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (129895418686333507043499907860885361 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-256978993836185943683875206000000000 : Int) * 1 < (0 : Int) * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge94 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (139474143789507423725204438410378985775038464 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-256978993836185943683875206000000000 : Int) * (167323537545 : Int) * (139474143789507423725204438410378985775038464 : Int) = (-41990853831470099929287254533433212177734375 : Int) * 129895418686333507043499907860885361 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-41990853831470099929287254533433212177734375) (139474143789507423725204438410378985775038464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (139474143789507423725204438410378985775038464 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (71410761620227800947304672466114040716819693568 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((178263695727 : Int) * 139474143789507423725204438410378985775038464 + (-41990853831470099929287254533433212177734375 : Int) * 549755813888) * (71410761620227800947304672466114040716819693568 : Int) = (1656320231319135189052204606947598803132552447 : Int) * 549755813888 * 139474143789507423725204438410378985775038464 := by decide +kernel
  have hBridge104 : (q11LiteralS005G022082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (1656320231319135189052204606947598803132552447) (71410761620227800947304672466114040716819693568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (17434267973688427965650554801297373221879808 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-256978993836185943683875206000000000 : Int) * (20915442193 : Int) * (17434267973688427965650554801297373221879808 : Int) = (-5248856728902392985077388024725553474609375 : Int) * 129895418686333507043499907860885361 * 137438953472 := by decide +kernel
  have hBridge109 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-5248856728902392985077388024725553474609375) (17434267973688427965650554801297373221879808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (17434267973688427965650554801297373221879808 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (4463172601264237559206542029132127544801230848 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((11141480983 : Int) * 17434267973688427965650554801297373221879808 + (-5248856728902392985077388024725553474609375 : Int) * 34359738368) * (4463172601264237559206542029132127544801230848 : Int) = (103520014473595006541039442864564769624589863 : Int) * 34359738368 * 17434267973688427965650554801297373221879808 := by decide +kernel
  have hBridge114 : (q11LiteralS005G022082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (103520014473595006541039442864564769624589863) (4463172601264237559206542029132127544801230848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (71410761620227800947304672466114040716819693568 : Nat) := by decide +kernel
  have hInt116 : (-332094104946 : Int) * 71410761620227800947304672466114040716819693568 ≤ (-21568751402561725006229668125041388236331202841 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-21568751402561725006229668125041388236331202841 : Int) * 1099511627776 < ((-332094104946 : Int) + 1) * 71410761620227800947304672466114040716819693568 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G022082FS01.v.lo + (q11LiteralS005G022082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-332094104946) 1099511627776 := root129_rdn_cert (-332094104946 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (142821523240455601894609344932228081433639387136 : Nat) := by decide +kernel
  have hInt120 : ((-332094104943 : Int) - 1) * 142821523240455601894609344932228081433639387136 < (-43137502804844599558683570858539276564801520321 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-43137502804844599558683570858539276564801520321 : Int) * 1099511627776 ≤ (-332094104943 : Int) * 142821523240455601894609344932228081433639387136 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G022082FS01.v.hi + (q11LiteralS005G022082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-332094104943) 1099511627776 := root129_rup_cert (-332094104943 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (71410761620227800947304672466114040716819693568 : Nat) := by decide +kernel
  have hInt124 : (25502365642 : Int) * 71410761620227800947304672466114040716819693568 ≤ (1656320231319135189052204606947598803132552447 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (1656320231319135189052204606947598803132552447 : Int) * 1099511627776 < ((25502365642 : Int) + 1) * 71410761620227800947304672466114040716819693568 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G022082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (25502365642) 1099511627776 := root129_rdn_cert (25502365642 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (4463172601264237559206542029132127544801230848 : Nat) := by decide +kernel
  have hInt128 : ((25502365647 : Int) - 1) * 4463172601264237559206542029132127544801230848 < (103520014473595006541039442864564769624589863 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (103520014473595006541039442864564769624589863 : Int) * 1099511627776 ≤ (25502365647 : Int) * 4463172601264237559206542029132127544801230848 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G022082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (25502365647) 1099511627776 := root129_rup_cert (25502365647 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-19059616403098377456500092139114639 : Int) * 129895418686333507043499907860885361 = (-19059616403098377456500092139114639 : Int) * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge134 : q11LiteralS005G022082FS01.c1 = q11LiteralS005G022082FS02.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (39552340898933887257473461645572347433864046654614391 : Int) * 46815616964654351478963934697923683691135953345385609 = (39552340898933887257473461645572347433864046654614391 : Int) * 46815616964654351478963934697923683691135953345385609 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS01.c1) - q11LiteralS005G022082FS01.c0) = q11LiteralS005G022082FS02.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-128489496918092971841937603000000000 : Int) * 129895418686333507043499907860885361 = (-128489496918092971841937603000000000 : Int) * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge142 : q11LiteralS005G022082FS01.s1 = q11LiteralS005G022082FS02.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (25046243654403628215011629565883062903108560500000000 : Int) * 46815616964654351478963934697923683691135953345385609 = (25046243654403628215011629565883062903108560500000000 : Int) * 46815616964654351478963934697923683691135953345385609 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS01.s1) - q11LiteralS005G022082FS01.s0) = q11LiteralS005G022082FS02.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-332094104946 : Int) * 549755813888 = (-166047052473 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G022082FS01.v.lo + (q11LiteralS005G022082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G022082FS02.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-332094104943 : Int) * 1099511627776 = (-332094104943 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G022082FS01.v.hi + (q11LiteralS005G022082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G022082FS02.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (25502365642 : Int) * 549755813888 = (12751182821 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G022082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G022082FS02.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (25502365647 : Int) * 1099511627776 = (25502365647 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G022082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G022082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G022082FS02.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G022082FS03 : FS := ⟨((39552340898933887257473461645572347433864046654614391 : Rat) / 46815616964654351478963934697923683691135953345385609), ((-16146281840831366577544014663061699488351232826683647976553541215899679 : Rat) / 16872819795697880040696412319732317268920673864087570023446458784100321), ((25046243654403628215011629565883062903108560500000000 : Rat) / 46815616964654351478963934697923683691135953345385609), ((4897921046171886446982778951500248788040745147975581403740634000000000 : Rat) / 16872819795697880040696412319732317268920673864087570023446458784100321), ⟨((-277562022093 : Rat) / 1099511627776), ((-34695252761 : Rat) / 137438953472)⟩, ⟨((129098547543 : Rat) / 1099511627776), ((64549273775 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G022082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 3 = q11LiteralS005G022082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 2 q11LiteralS005G022082FS02 q11LiteralS005G022082FS03
    q11LiteralS005G022082FS02_exact ?_
  have hBridge1 : q11LiteralS005G022082FS03.c0 = N3.frac (39552340898933887257473461645572347433864046654614391) (46815616964654351478963934697923683691135953345385609) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G022082FS03.c1 = N3.frac (-16146281840831366577544014663061699488351232826683647976553541215899679) (16872819795697880040696412319732317268920673864087570023446458784100321) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G022082FS03.s0 = N3.frac (25046243654403628215011629565883062903108560500000000) (46815616964654351478963934697923683691135953345385609) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G022082FS03.s1 = N3.frac (4897921046171886446982778951500248788040745147975581403740634000000000) (16872819795697880040696412319732317268920673864087570023446458784100321) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G022082FS03.v.lo = N3.frac (-277562022093) (1099511627776) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G022082FS03.v.hi = N3.frac (-34695252761) (137438953472) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G022082FS03.d.lo = N3.frac (129098547543) (1099511627776) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G022082FS03.d.hi = N3.frac (64549273775) (549755813888) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G022082C = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G022082S = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G022082FS02.c0 = N3.frac (-19059616403098377456500092139114639) (129895418686333507043499907860885361) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G022082FS02.c1 = N3.frac (39552340898933887257473461645572347433864046654614391) (46815616964654351478963934697923683691135953345385609) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G022082FS02.s0 = N3.frac (-128489496918092971841937603000000000) (129895418686333507043499907860885361) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G022082FS02.s1 = N3.frac (25046243654403628215011629565883062903108560500000000) (46815616964654351478963934697923683691135953345385609) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G022082FS02.v.lo = N3.frac (-166047052473) (549755813888) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G022082FS02.v.hi = N3.frac (-332094104943) (1099511627776) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G022082FS02.d.lo = N3.frac (12751182821) (549755813888) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G022082FS02.d.hi = N3.frac (25502365647) (1099511627776) := by simp only [q11LiteralS005G022082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-470820140357727538 : Int) * (39552340898933887257473461645572347433864046654614391 : Int) * (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) = (-18622038693512740181220197571638556533748535635288882453107082431799358 : Int) * 360410070178863769 * 46815616964654351478963934697923683691135953345385609 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS02.c1) = N3.frac (-18622038693512740181220197571638556533748535635288882453107082431799358) (16872819795697880040696412319732317268920673864087570023446458784100321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-18622038693512740181220197571638556533748535635288882453107082431799358 : Int) * 129895418686333507043499907860885361 - (-19059616403098377456500092139114639 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321) * (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) = (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS02.c1) - q11LiteralS005G022082FS02.c0) = N3.frac (-16146281840831366577544014663061699488351232826683647976553541215899679) (16872819795697880040696412319732317268920673864087570023446458784100321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-470820140357727538 : Int) * (25046243654403628215011629565883062903108560500000000 : Int) * (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) = (-11792275952800158931337658313460647785641735778036627894389049000000000 : Int) * 360410070178863769 * 46815616964654351478963934697923683691135953345385609 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS02.s1) = N3.frac (-11792275952800158931337658313460647785641735778036627894389049000000000) (16872819795697880040696412319732317268920673864087570023446458784100321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-11792275952800158931337658313460647785641735778036627894389049000000000 : Int) * 129895418686333507043499907860885361 - (-128489496918092971841937603000000000 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321) * (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) = (4897921046171886446982778951500248788040745147975581403740634000000000 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS02.s1) - q11LiteralS005G022082FS02.s0) = N3.frac (4897921046171886446982778951500248788040745147975581403740634000000000) (16872819795697880040696412319732317268920673864087570023446458784100321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((2 : Nat) : Rat) + 1) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3 : Int) * (25046243654403628215011629565883062903108560500000000 : Int) * (46815616964654351478963934697923683691135953345385609 : Int) = (75138730963210884645034888697649188709325681500000000 : Int) * 1 * 46815616964654351478963934697923683691135953345385609 := by decide +kernel
  have hBridge66 : ((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) = N3.frac (75138730963210884645034888697649188709325681500000000) (46815616964654351478963934697923683691135953345385609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (46815616964654351478963934697923683691135953345385609 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 46815616964654351478963934697923683691135953345385609 ≤ (39552340898933887257473461645572347433864046654614391 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G022082FS02.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (12868578803536206562959317215427959075665759021325630922498768896 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (39552340898933887257473461645572347433864046654614391 : Int) * (16136548717 : Int) * (12868578803536206562959317215427959075665759021325630922498768896 : Int) = (638238275787038245092406036178409171714597124396945993220786347 : Int) * 46815616964654351478963934697923683691135953345385609 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralS005G022082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (638238275787038245092406036178409171714597124396945993220786347) (12868578803536206562959317215427959075665759021325630922498768896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (12868578803536206562959317215427959075665759021325630922498768896 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (25737157607072413125918634430855918151331518042651261844997537792 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-166047052473 : Int) * 12868578803536206562959317215427959075665759021325630922498768896 + (638238275787038245092406036178409171714597124396945993220786347 : Int) * 549755813888) * (25737157607072413125918634430855918151331518042651261844997537792 : Int) = (-6497118655111753596150497548103860966582311721324232123600488363 : Int) * 549755813888 * 12868578803536206562959317215427959075665759021325630922498768896 := by decide +kernel
  have hBridge80 : (q11LiteralS005G022082FS02.v.lo + (q11LiteralS005G022082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-6497118655111753596150497548103860966582311721324232123600488363) (25737157607072413125918634430855918151331518042651261844997537792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (51474315214144826251837268861711836302663036085302523689995075584 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (39552340898933887257473461645572347433864046654614391 : Int) * (64546194869 : Int) * (51474315214144826251837268861711836302663036085302523689995075584 : Int) = (2552953103187705321268558031971110148503960845021648019537759779 : Int) * 46815616964654351478963934697923683691135953345385609 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G022082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (2552953103187705321268558031971110148503960845021648019537759779) (51474315214144826251837268861711836302663036085302523689995075584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (51474315214144826251837268861711836302663036085302523689995075584 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (12868578803536206562959317215427959075665759021325630922498768896 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-332094104943 : Int) * 51474315214144826251837268861711836302663036085302523689995075584 + (2552953103187705321268558031971110148503960845021648019537759779 : Int) * 1099511627776) * (12868578803536206562959317215427959075665759021325630922498768896 : Int) = (-3248559327510877000127024538628339166856320011035298085127551377 : Int) * 1099511627776 * 51474315214144826251837268861711836302663036085302523689995075584 := by decide +kernel
  have hBridge90 : (q11LiteralS005G022082FS02.v.hi + (q11LiteralS005G022082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-3248559327510877000127024538628339166856320011035298085127551377) (12868578803536206562959317215427959075665759021325630922498768896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (46815616964654351478963934697923683691135953345385609 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 46815616964654351478963934697923683691135953345385609 ≤ (75138730963210884645034888697649188709325681500000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (50267885951313306886559832872765465139319371177053245791010816 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (75138730963210884645034888697649188709325681500000000 : Int) * (16136548717 : Int) * (50267885951313306886559832872765465139319371177053245791010816 : Int) = (4736249190318003026637784115758940691342032077124904826171875 : Int) * 46815616964654351478963934697923683691135953345385609 * 274877906944 := by decide +kernel
  have hBridge99 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (4736249190318003026637784115758940691342032077124904826171875) (50267885951313306886559832872765465139319371177053245791010816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (50267885951313306886559832872765465139319371177053245791010816 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (25737157607072413125918634430855918151331518042651261844997537792 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((12751182821 : Int) * 50267885951313306886559832872765465139319371177053245791010816 + (4736249190318003026637784115758940691342032077124904826171875 : Int) * 549755813888) * (25737157607072413125918634430855918151331518042651261844997537792 : Int) = (3021914076237034280420006334267307933818571061761089728101422989 : Int) * 549755813888 * 50267885951313306886559832872765465139319371177053245791010816 := by decide +kernel
  have hBridge104 : (q11LiteralS005G022082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (3021914076237034280420006334267307933818571061761089728101422989) (25737157607072413125918634430855918151331518042651261844997537792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (201071543805253227546239331491061860557277484708212983164043264 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (75138730963210884645034888697649188709325681500000000 : Int) * (64546194869 : Int) * (201071543805253227546239331491061860557277484708212983164043264 : Int) = (18944996761565522774376178981180430299343320451895422748046875 : Int) * 46815616964654351478963934697923683691135953345385609 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (18944996761565522774376178981180430299343320451895422748046875) (201071543805253227546239331491061860557277484708212983164043264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (201071543805253227546239331491061860557277484708212983164043264 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (51474315214144826251837268861711836302663036085302523689995075584 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((25502365647 : Int) * 201071543805253227546239331491061860557277484708212983164043264 + (18944996761565522774376178981180430299343320451895422748046875 : Int) * 1099511627776) * (51474315214144826251837268861711836302663036085302523689995075584 : Int) = (6043828152783285376626495310574470429824409730687184904429774023 : Int) * 1099511627776 * 201071543805253227546239331491061860557277484708212983164043264 := by decide +kernel
  have hBridge114 : (q11LiteralS005G022082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (6043828152783285376626495310574470429824409730687184904429774023) (51474315214144826251837268861711836302663036085302523689995075584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (25737157607072413125918634430855918151331518042651261844997537792 : Nat) := by decide +kernel
  have hInt116 : (-277562022093 : Int) * 25737157607072413125918634430855918151331518042651261844997537792 ≤ (-6497118655111753596150497548103860966582311721324232123600488363 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-6497118655111753596150497548103860966582311721324232123600488363 : Int) * 1099511627776 < ((-277562022093 : Int) + 1) * 25737157607072413125918634430855918151331518042651261844997537792 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G022082FS02.v.lo + (q11LiteralS005G022082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-277562022093) 1099511627776 := root129_rdn_cert (-277562022093 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (12868578803536206562959317215427959075665759021325630922498768896 : Nat) := by decide +kernel
  have hInt120 : ((-277562022088 : Int) - 1) * 12868578803536206562959317215427959075665759021325630922498768896 < (-3248559327510877000127024538628339166856320011035298085127551377 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-3248559327510877000127024538628339166856320011035298085127551377 : Int) * 1099511627776 ≤ (-277562022088 : Int) * 12868578803536206562959317215427959075665759021325630922498768896 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G022082FS02.v.hi + (q11LiteralS005G022082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-277562022088) 1099511627776 := root129_rup_cert (-277562022088 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (25737157607072413125918634430855918151331518042651261844997537792 : Nat) := by decide +kernel
  have hInt124 : (129098547543 : Int) * 25737157607072413125918634430855918151331518042651261844997537792 ≤ (3021914076237034280420006334267307933818571061761089728101422989 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (3021914076237034280420006334267307933818571061761089728101422989 : Int) * 1099511627776 < ((129098547543 : Int) + 1) * 25737157607072413125918634430855918151331518042651261844997537792 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G022082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (129098547543) 1099511627776 := root129_rdn_cert (129098547543 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (51474315214144826251837268861711836302663036085302523689995075584 : Nat) := by decide +kernel
  have hInt128 : ((129098547550 : Int) - 1) * 51474315214144826251837268861711836302663036085302523689995075584 < (6043828152783285376626495310574470429824409730687184904429774023 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (6043828152783285376626495310574470429824409730687184904429774023 : Int) * 1099511627776 ≤ (129098547550 : Int) * 51474315214144826251837268861711836302663036085302523689995075584 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G022082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (129098547550) 1099511627776 := root129_rup_cert (129098547550 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (39552340898933887257473461645572347433864046654614391 : Int) * 46815616964654351478963934697923683691135953345385609 = (39552340898933887257473461645572347433864046654614391 : Int) * 46815616964654351478963934697923683691135953345385609 := by decide +kernel
  have hBridge134 : q11LiteralS005G022082FS02.c1 = q11LiteralS005G022082FS03.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 = (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS02.c1) - q11LiteralS005G022082FS02.c0) = q11LiteralS005G022082FS03.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (25046243654403628215011629565883062903108560500000000 : Int) * 46815616964654351478963934697923683691135953345385609 = (25046243654403628215011629565883062903108560500000000 : Int) * 46815616964654351478963934697923683691135953345385609 := by decide +kernel
  have hBridge142 : q11LiteralS005G022082FS02.s1 = q11LiteralS005G022082FS03.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (4897921046171886446982778951500248788040745147975581403740634000000000 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 = (4897921046171886446982778951500248788040745147975581403740634000000000 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS02.s1) - q11LiteralS005G022082FS02.s0) = q11LiteralS005G022082FS03.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-277562022093 : Int) * 1099511627776 = (-277562022093 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G022082FS02.v.lo + (q11LiteralS005G022082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G022082FS03.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-277562022088 : Int) * 137438953472 = (-34695252761 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G022082FS02.v.hi + (q11LiteralS005G022082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G022082FS03.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (129098547543 : Int) * 1099511627776 = (129098547543 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G022082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G022082FS03.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (129098547550 : Int) * 549755813888 = (64549273775 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G022082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G022082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G022082FS03.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G022082FS04 : FS := ⟨((-16146281840831366577544014663061699488351232826683647976553541215899679 : Rat) / 16872819795697880040696412319732317268920673864087570023446458784100321), ((2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Rat) / 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849), ((4897921046171886446982778951500248788040745147975581403740634000000000 : Rat) / 16872819795697880040696412319732317268920673864087570023446458784100321), ((-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Rat) / 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849), ⟨((-293401254433 : Rat) / 1099511627776), ((-146700627213 : Rat) / 549755813888)⟩, ⟨((74158830967 : Rat) / 549755813888), ((148317661943 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G022082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 4 = q11LiteralS005G022082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 3 q11LiteralS005G022082FS03 q11LiteralS005G022082FS04
    q11LiteralS005G022082FS03_exact ?_
  have hBridge1 : q11LiteralS005G022082FS04.c0 = N3.frac (-16146281840831366577544014663061699488351232826683647976553541215899679) (16872819795697880040696412319732317268920673864087570023446458784100321) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G022082FS04.c1 = N3.frac (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G022082FS04.s0 = N3.frac (4897921046171886446982778951500248788040745147975581403740634000000000) (16872819795697880040696412319732317268920673864087570023446458784100321) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G022082FS04.s1 = N3.frac (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G022082FS04.v.lo = N3.frac (-293401254433) (1099511627776) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G022082FS04.v.hi = N3.frac (-146700627213) (549755813888) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G022082FS04.d.lo = N3.frac (74158830967) (549755813888) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G022082FS04.d.hi = N3.frac (148317661943) (1099511627776) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G022082C = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G022082S = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G022082FS03.c0 = N3.frac (39552340898933887257473461645572347433864046654614391) (46815616964654351478963934697923683691135953345385609) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G022082FS03.c1 = N3.frac (-16146281840831366577544014663061699488351232826683647976553541215899679) (16872819795697880040696412319732317268920673864087570023446458784100321) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G022082FS03.s0 = N3.frac (25046243654403628215011629565883062903108560500000000) (46815616964654351478963934697923683691135953345385609) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G022082FS03.s1 = N3.frac (4897921046171886446982778951500248788040745147975581403740634000000000) (16872819795697880040696412319732317268920673864087570023446458784100321) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G022082FS03.v.lo = N3.frac (-277562022093) (1099511627776) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G022082FS03.v.hi = N3.frac (-34695252761) (137438953472) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G022082FS03.d.lo = N3.frac (129098547543) (1099511627776) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G022082FS03.d.hi = N3.frac (64549273775) (549755813888) := by simp only [q11LiteralS005G022082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-470820140357727538 : Int) * (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) = (7601994682555651379205306478785068633796417108695537074385977088276837117080378623660302 : Int) * 360410070178863769 * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS03.c1) = N3.frac (7601994682555651379205306478785068633796417108695537074385977088276837117080378623660302) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((7601994682555651379205306478785068633796417108695537074385977088276837117080378623660302 : Int) * 46815616964654351478963934697923683691135953345385609 - (39552340898933887257473461645572347433864046654614391 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) * (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) = (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 * 46815616964654351478963934697923683691135953345385609 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS03.c1) - q11LiteralS005G022082FS03.c0) = N3.frac (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-470820140357727538 : Int) * (4897921046171886446982778951500248788040745147975581403740634000000000 : Int) * (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) = (-2306039874419715278197987827029117387138579361607483558561312243247480991379092000000000 : Int) * 360410070178863769 * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS03.s1) = N3.frac (-2306039874419715278197987827029117387138579361607483558561312243247480991379092000000000) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (46815616964654351478963934697923683691135953345385609 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2306039874419715278197987827029117387138579361607483558561312243247480991379092000000000 : Int) * 46815616964654351478963934697923683691135953345385609 - (25046243654403628215011629565883062903108560500000000 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) * (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) = (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 * 46815616964654351478963934697923683691135953345385609 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS03.s1) - q11LiteralS005G022082FS03.s0) = N3.frac (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((3 : Nat) : Rat) + 1) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4 : Int) * (4897921046171886446982778951500248788040745147975581403740634000000000 : Int) * (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) = (19591684184687545787931115806000995152162980591902325614962536000000000 : Int) * 1 * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge66 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) = N3.frac (19591684184687545787931115806000995152162980591902325614962536000000000) (16872819795697880040696412319732317268920673864087570023446458784100321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * 1 < (0 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge70 : q11LiteralS005G022082FS03.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (18551861558738891845458493434312140324943444854921743905487998383289037690394116096 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * (16551953917 : Int) * (18551861558738891845458493434312140324943444854921743905487998383289037690394116096 : Int) = (-267252512960334708559642537742169532058892084057405389245364510688731634503092643 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G022082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-267252512960334708559642537742169532058892084057405389245364510688731634503092643) (18551861558738891845458493434312140324943444854921743905487998383289037690394116096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (18551861558738891845458493434312140324943444854921743905487998383289037690394116096 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1159491347421180740341155839644508770308965303432608994092999898955564855649632256 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-277562022093 : Int) * 18551861558738891845458493434312140324943444854921743905487998383289037690394116096 + (-267252512960334708559642537742169532058892084057405389245364510688731634503092643 : Int) * 1099511627776) * (1159491347421180740341155839644508770308965303432608994092999898955564855649632256 : Int) = (-309406655866564839673042742071096772356321099086607948711243439482737428064592781 : Int) * 1099511627776 * 18551861558738891845458493434312140324943444854921743905487998383289037690394116096 := by decide +kernel
  have hBridge80 : (q11LiteralS005G022082FS03.v.lo + (q11LiteralS005G022082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-309406655866564839673042742071096772356321099086607948711243439482737428064592781) (1159491347421180740341155839644508770308965303432608994092999898955564855649632256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (4637965389684722961364623358578035081235861213730435976371999595822259422598529024 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * (4137988479 : Int) * (4637965389684722961364623358578035081235861213730435976371999595822259422598529024 : Int) = (-66813128236047106679702792791156379348957596142263539104670215678044523321798241 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G022082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-66813128236047106679702792791156379348957596142263539104670215678044523321798241) (4637965389684722961364623358578035081235861213730435976371999595822259422598529024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (4637965389684722961364623358578035081235861213730435976371999595822259422598529024 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (4637965389684722961364623358578035081235861213730435976371999595822259422598529024 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-34695252761 : Int) * 4637965389684722961364623358578035081235861213730435976371999595822259422598529024 + (-66813128236047106679702792791156379348957596142263539104670215678044523321798241 : Int) * 137438953472) * (4637965389684722961364623358578035081235861213730435976371999595822259422598529024 : Int) = (-1237626623441131763487340776589130570359853574888193144308193383407503253474270803 : Int) * 137438953472 * 4637965389684722961364623358578035081235861213730435976371999595822259422598529024 := by decide +kernel
  have hBridge90 : (q11LiteralS005G022082FS03.v.hi + (q11LiteralS005G022082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-1237626623441131763487340776589130570359853574888193144308193383407503253474270803) (4637965389684722961364623358578035081235861213730435976371999595822259422598529024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 ≤ (19591684184687545787931115806000995152162980591902325614962536000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1132315768965996816739409999652840596004848929133407220793945213823793804345344 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (19591684184687545787931115806000995152162980591902325614962536000000000 : Int) * (4137988479 : Int) * (1132315768965996816739409999652840596004848929133407220793945213823793804345344 : Int) = (19792520371202044112608382434288798096236637114158306662114639644683287109375 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 * 274877906944 := by decide +kernel
  have hBridge99 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (19792520371202044112608382434288798096236637114158306662114639644683287109375) (1132315768965996816739409999652840596004848929133407220793945213823793804345344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1132315768965996816739409999652840596004848929133407220793945213823793804345344 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (18551861558738891845458493434312140324943444854921743905487998383289037690394116096 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((129098547543 : Int) * 1132315768965996816739409999652840596004848929133407220793945213823793804345344 + (19792520371202044112608382434288798096236637114158306662114639644683287109375 : Int) * 1099511627776) * (18551861558738891845458493434312140324943444854921743905487998383289037690394116096 : Int) = (2502537182341148604039132298491881145984056593616876375339330539992656239100061303 : Int) * 1099511627776 * 1132315768965996816739409999652840596004848929133407220793945213823793804345344 := by decide +kernel
  have hBridge104 : (q11LiteralS005G022082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (2502537182341148604039132298491881145984056593616876375339330539992656239100061303) (18551861558738891845458493434312140324943444854921743905487998383289037690394116096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (4529263075863987266957639998611362384019395716533628883175780855295175217381376 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (19591684184687545787931115806000995152162980591902325614962536000000000 : Int) * (16551953917 : Int) * (4529263075863987266957639998611362384019395716533628883175780855295175217381376 : Int) = (79170081489591302472085762595536812454771010163704266832028462293323611328125 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (79170081489591302472085762595536812454771010163704266832028462293323611328125) (4529263075863987266957639998611362384019395716533628883175780855295175217381376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (4529263075863987266957639998611362384019395716533628883175780855295175217381376 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (9275930779369445922729246717156070162471722427460871952743999191644518845197058048 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((64549273775 : Int) * 4529263075863987266957639998611362384019395716533628883175780855295175217381376 + (79170081489591302472085762595536812454771010163704266832028462293323611328125 : Int) * 549755813888) * (9275930779369445922729246717156070162471722427460871952743999191644518845197058048 : Int) = (1251268591239425013396852502282343574014091904825742036489922927885871993294381775 : Int) * 549755813888 * 4529263075863987266957639998611362384019395716533628883175780855295175217381376 := by decide +kernel
  have hBridge114 : (q11LiteralS005G022082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (1251268591239425013396852502282343574014091904825742036489922927885871993294381775) (9275930779369445922729246717156070162471722427460871952743999191644518845197058048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (1159491347421180740341155839644508770308965303432608994092999898955564855649632256 : Nat) := by decide +kernel
  have hInt116 : (-293401254433 : Int) * 1159491347421180740341155839644508770308965303432608994092999898955564855649632256 ≤ (-309406655866564839673042742071096772356321099086607948711243439482737428064592781 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-309406655866564839673042742071096772356321099086607948711243439482737428064592781 : Int) * 1099511627776 < ((-293401254433 : Int) + 1) * 1159491347421180740341155839644508770308965303432608994092999898955564855649632256 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G022082FS03.v.lo + (q11LiteralS005G022082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-293401254433) 1099511627776 := root129_rdn_cert (-293401254433 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (4637965389684722961364623358578035081235861213730435976371999595822259422598529024 : Nat) := by decide +kernel
  have hInt120 : ((-293401254426 : Int) - 1) * 4637965389684722961364623358578035081235861213730435976371999595822259422598529024 < (-1237626623441131763487340776589130570359853574888193144308193383407503253474270803 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-1237626623441131763487340776589130570359853574888193144308193383407503253474270803 : Int) * 1099511627776 ≤ (-293401254426 : Int) * 4637965389684722961364623358578035081235861213730435976371999595822259422598529024 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G022082FS03.v.hi + (q11LiteralS005G022082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-293401254426) 1099511627776 := root129_rup_cert (-293401254426 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (18551861558738891845458493434312140324943444854921743905487998383289037690394116096 : Nat) := by decide +kernel
  have hInt124 : (148317661934 : Int) * 18551861558738891845458493434312140324943444854921743905487998383289037690394116096 ≤ (2502537182341148604039132298491881145984056593616876375339330539992656239100061303 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (2502537182341148604039132298491881145984056593616876375339330539992656239100061303 : Int) * 1099511627776 < ((148317661934 : Int) + 1) * 18551861558738891845458493434312140324943444854921743905487998383289037690394116096 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G022082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (148317661934) 1099511627776 := root129_rdn_cert (148317661934 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (9275930779369445922729246717156070162471722427460871952743999191644518845197058048 : Nat) := by decide +kernel
  have hInt128 : ((148317661943 : Int) - 1) * 9275930779369445922729246717156070162471722427460871952743999191644518845197058048 < (1251268591239425013396852502282343574014091904825742036489922927885871993294381775 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (1251268591239425013396852502282343574014091904825742036489922927885871993294381775 : Int) * 1099511627776 ≤ (148317661943 : Int) * 9275930779369445922729246717156070162471722427460871952743999191644518845197058048 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G022082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (148317661943) 1099511627776 := root129_rup_cert (148317661943 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 = (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge134 : q11LiteralS005G022082FS03.c1 = q11LiteralS005G022082FS04.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 = (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS03.c1) - q11LiteralS005G022082FS03.c0) = q11LiteralS005G022082FS04.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (4897921046171886446982778951500248788040745147975581403740634000000000 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 = (4897921046171886446982778951500248788040745147975581403740634000000000 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge142 : q11LiteralS005G022082FS03.s1 = q11LiteralS005G022082FS04.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 = (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS03.s1) - q11LiteralS005G022082FS03.s0) = q11LiteralS005G022082FS04.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-293401254433 : Int) * 1099511627776 = (-293401254433 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G022082FS03.v.lo + (q11LiteralS005G022082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G022082FS04.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-293401254426 : Int) * 549755813888 = (-146700627213 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G022082FS03.v.hi + (q11LiteralS005G022082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G022082FS04.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (148317661934 : Int) * 549755813888 = (74158830967 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G022082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G022082FS04.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (148317661943 : Int) * 1099511627776 = (148317661943 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G022082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G022082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G022082FS04.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G022082FS05 : FS := ⟨((2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Rat) / 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849), ((937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Rat) / 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881), ((-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Rat) / 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849), ((1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Rat) / 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881), ⟨((-294937320913 : Rat) / 1099511627776), ((-294937320905 : Rat) / 1099511627776)⟩, ⟨((165644214181 : Rat) / 1099511627776), ((41411053549 : Rat) / 274877906944)⟩⟩
theorem q11LiteralS005G022082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 5 = q11LiteralS005G022082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 4 q11LiteralS005G022082FS04 q11LiteralS005G022082FS05
    q11LiteralS005G022082FS04_exact ?_
  have hBridge1 : q11LiteralS005G022082FS05.c0 = N3.frac (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G022082FS05.c1 = N3.frac (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G022082FS05.s0 = N3.frac (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G022082FS05.s1 = N3.frac (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G022082FS05.v.lo = N3.frac (-294937320913) (1099511627776) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G022082FS05.v.hi = N3.frac (-294937320905) (1099511627776) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G022082FS05.d.lo = N3.frac (165644214181) (1099511627776) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G022082FS05.d.hi = N3.frac (41411053549) (274877906944) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G022082C = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G022082S = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G022082FS04.c0 = N3.frac (-16146281840831366577544014663061699488351232826683647976553541215899679) (16872819795697880040696412319732317268920673864087570023446458784100321) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G022082FS04.c1 = N3.frac (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G022082FS04.s0 = N3.frac (4897921046171886446982778951500248788040745147975581403740634000000000) (16872819795697880040696412319732317268920673864087570023446458784100321) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G022082FS04.s1 = N3.frac (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G022082FS04.v.lo = N3.frac (-293401254433) (1099511627776) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G022082FS04.v.hi = N3.frac (-146700627213) (549755813888) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G022082FS04.d.lo = N3.frac (74158830967) (549755813888) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G022082FS04.d.hi = N3.frac (148317661943) (1099511627776) := by simp only [q11LiteralS005G022082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-470820140357727538 : Int) * (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) = (-1160254690552609782845012802237016538402472852787444358787141727960061135786952305922164146616054191398238 : Int) * 360410070178863769 * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS04.c1) = N3.frac (-1160254690552609782845012802237016538402472852787444358787141727960061135786952305922164146616054191398238) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1160254690552609782845012802237016538402472852787444358787141727960061135786952305922164146616054191398238 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 - (-16146281840831366577544014663061699488351232826683647976553541215899679 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) * (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) = (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS04.c1) - q11LiteralS005G022082FS04.c0) = N3.frac (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-470820140357727538 : Int) * (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Int) * (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) = (2617492639498565758409910394258330240054366824687431872607762186315856006340672117662951128647185000000000 : Int) * 360410070178863769 * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS04.s1) = N3.frac (2617492639498565758409910394258330240054366824687431872607762186315856006340672117662951128647185000000000) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16872819795697880040696412319732317268920673864087570023446458784100321 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2617492639498565758409910394258330240054366824687431872607762186315856006340672117662951128647185000000000 : Int) * 16872819795697880040696412319732317268920673864087570023446458784100321 - (4897921046171886446982778951500248788040745147975581403740634000000000 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) * (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) = (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 * 16872819795697880040696412319732317268920673864087570023446458784100321 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS04.s1) - q11LiteralS005G022082FS04.s0) = N3.frac (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((4 : Nat) : Rat) + 1) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5 : Int) * (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Int) * (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) = (-27797160902141991757481823809557903128631890234749040177159360135148378098059662500000000 : Int) * 1 * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge66 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) = N3.frac (-27797160902141991757481823809557903128631890234749040177159360135148378098059662500000000) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 ≤ (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G022082FS04.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * (-3790498219 : Int) * (6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 : Int) = (-9341026351983415892930682607807401167540872945333084167638718536333250703451433826415022996001069 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G022082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-9341026351983415892930682607807401167540872945333084167638718536333250703451433826415022996001069) (6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-293401254433 : Int) * 6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 + (-9341026351983415892930682607807401167540872945333084167638718536333250703451433826415022996001069 : Int) * 1099511627776) * (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 : Int) = (-896776709616045760345024488552423834440198401382560203758757420195294155982322427307574856282095843 : Int) * 1099511627776 * 6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 := by decide +kernel
  have hBridge80 : (q11LiteralS005G022082FS04.v.lo + (q11LiteralS005G022082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-896776709616045760345024488552423834440198401382560203758757420195294155982322427307574856282095843) (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * (-1895249109 : Int) * (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 : Int) = (-4670513174759544545733320554610917100232358444678834837077993081596901687606347133937416842085459 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G022082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-4670513174759544545733320554610917100232358444678834837077993081596901687606347133937416842085459) (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (417892357895853062631648617694815660317844565448734676505872762279340754958035350464652088772132864 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-146700627213 : Int) * 3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 + (-4670513174759544545733320554610917100232358444678834837077993081596901687606347133937416842085459 : Int) * 549755813888) * (417892357895853062631648617694815660317844565448734676505872762279340754958035350464652088772132864 : Int) = (-112097088699191203420112835756238424659829606432879383963540671175252106876992673130711928027198287 : Int) * 549755813888 * 3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 := by decide +kernel
  have hBridge90 : (q11LiteralS005G022082FS04.v.hi + (q11LiteralS005G022082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-112097088699191203420112835756238424659829606432879383963540671175252106876992673130711928027198287) (417892357895853062631648617694815660317844565448734676505872762279340754958035350464652088772132864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-27797160902141991757481823809557903128631890234749040177159360135148378098059662500000000 : Int) * 1 < (0 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge94 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (13059136184245408207239019302962989384932642670272958640808523821229398592438604702020377774129152 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-27797160902141991757481823809557903128631890234749040177159360135148378098059662500000000 : Int) * (-1895249109 : Int) * (13059136184245408207239019302962989384932642670272958640808523821229398592438604702020377774129152 : Int) = (205791189189508773710362385385779693704874618579663747009244060340430012395088632742053564453125 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 * 549755813888 := by decide +kernel
  have hBridge99 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (205791189189508773710362385385779693704874618579663747009244060340430012395088632742053564453125) (13059136184245408207239019302962989384932642670272958640808523821229398592438604702020377774129152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (13059136184245408207239019302962989384932642670272958640808523821229398592438604702020377774129152 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((74158830967 : Int) * 13059136184245408207239019302962989384932642670272958640808523821229398592438604702020377774129152 + (205791189189508773710362385385779693704874618579663747009244060340430012395088632742053564453125 : Int) * 549755813888) * (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 : Int) = (503652345187192027759091010788671171492162086291071244234748222177581293584725861404773491076913983 : Int) * 549755813888 * 13059136184245408207239019302962989384932642670272958640808523821229398592438604702020377774129152 := by decide +kernel
  have hBridge104 : (q11LiteralS005G022082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (503652345187192027759091010788671171492162086291071244234748222177581293584725861404773491076913983) (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (26118272368490816414478038605925978769865285340545917281617047642458797184877209404040755548258304 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-27797160902141991757481823809557903128631890234749040177159360135148378098059662500000000 : Int) * (-3790498219 : Int) * (26118272368490816414478038605925978769865285340545917281617047642458797184877209404040755548258304 : Int) = (411582378487600207194716926074222761665834796255545815247976558872888775318100617429652685546875 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (411582378487600207194716926074222761665834796255545815247976558872888775318100617429652685546875) (26118272368490816414478038605925978769865285340545917281617047642458797184877209404040755548258304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (26118272368490816414478038605925978769865285340545917281617047642458797184877209404040755548258304 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((148317661943 : Int) * 26118272368490816414478038605925978769865285340545917281617047642458797184877209404040755548258304 + (411582378487600207194716926074222761665834796255545815247976558872888775318100617429652685546875 : Int) * 1099511627776) * (6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 : Int) = (1007304690456911423920469166414542133394513860574727756770878673520998574653272973005744940847356607 : Int) * 1099511627776 * 26118272368490816414478038605925978769865285340545917281617047642458797184877209404040755548258304 := by decide +kernel
  have hBridge114 : (q11LiteralS005G022082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (1007304690456911423920469166414542133394513860574727756770878673520998574653272973005744940847356607) (6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 : Nat) := by decide +kernel
  have hInt116 : (-294937320913 : Int) * 3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 ≤ (-896776709616045760345024488552423834440198401382560203758757420195294155982322427307574856282095843 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-896776709616045760345024488552423834440198401382560203758757420195294155982322427307574856282095843 : Int) * 1099511627776 < ((-294937320913 : Int) + 1) * 3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G022082FS04.v.lo + (q11LiteralS005G022082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-294937320913) 1099511627776 := root129_rdn_cert (-294937320913 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (417892357895853062631648617694815660317844565448734676505872762279340754958035350464652088772132864 : Nat) := by decide +kernel
  have hInt120 : ((-294937320905 : Int) - 1) * 417892357895853062631648617694815660317844565448734676505872762279340754958035350464652088772132864 < (-112097088699191203420112835756238424659829606432879383963540671175252106876992673130711928027198287 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-112097088699191203420112835756238424659829606432879383963540671175252106876992673130711928027198287 : Int) * 1099511627776 ≤ (-294937320905 : Int) * 417892357895853062631648617694815660317844565448734676505872762279340754958035350464652088772132864 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G022082FS04.v.hi + (q11LiteralS005G022082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-294937320905) 1099511627776 := root129_rup_cert (-294937320905 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 : Nat) := by decide +kernel
  have hInt124 : (165644214181 : Int) * 3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 ≤ (503652345187192027759091010788671171492162086291071244234748222177581293584725861404773491076913983 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (503652345187192027759091010788671171492162086291071244234748222177581293584725861404773491076913983 : Int) * 1099511627776 < ((165644214181 : Int) + 1) * 3343138863166824501053188941558525282542756523589877412046982098234726039664282803717216710177062912 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G022082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (165644214181) 1099511627776 := root129_rdn_cert (165644214181 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 : Nat) := by decide +kernel
  have hInt128 : ((165644214196 : Int) - 1) * 6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 < (1007304690456911423920469166414542133394513860574727756770878673520998574653272973005744940847356607 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (1007304690456911423920469166414542133394513860574727756770878673520998574653272973005744940847356607 : Int) * 1099511627776 ≤ (165644214196 : Int) * 6686277726333649002106377883117050565085513047179754824093964196469452079328565607434433420354125824 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G022082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (165644214196) 1099511627776 := root129_rup_cert (165644214196 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 = (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge134 : q11LiteralS005G022082FS04.c1 = q11LiteralS005G022082FS05.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 = (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS04.c1) - q11LiteralS005G022082FS04.c0) = q11LiteralS005G022082FS05.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 = (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge142 : q11LiteralS005G022082FS04.s1 = q11LiteralS005G022082FS05.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 = (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS04.s1) - q11LiteralS005G022082FS04.s0) = q11LiteralS005G022082FS05.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-294937320913 : Int) * 1099511627776 = (-294937320913 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G022082FS04.v.lo + (q11LiteralS005G022082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G022082FS05.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-294937320905 : Int) * 1099511627776 = (-294937320905 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G022082FS04.v.hi + (q11LiteralS005G022082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G022082FS05.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (165644214181 : Int) * 1099511627776 = (165644214181 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G022082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G022082FS05.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (165644214196 : Int) * 274877906944 = (41411053549 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G022082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G022082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G022082FS05.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G022082FS06 : FS := ⟨((937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Rat) / 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881), ((-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Rat) / 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489), ((1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Rat) / 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881), ((-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000 : Rat) / 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489), ⟨((-298624731497 : Rat) / 1099511627776), ((-298624731487 : Rat) / 1099511627776)⟩, ⟨((14858245791 : Rat) / 137438953472), ((118865966349 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G022082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 6 = q11LiteralS005G022082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 5 q11LiteralS005G022082FS05 q11LiteralS005G022082FS06
    q11LiteralS005G022082FS05_exact ?_
  have hBridge1 : q11LiteralS005G022082FS06.c0 = N3.frac (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G022082FS06.c1 = N3.frac (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G022082FS06.s0 = N3.frac (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G022082FS06.s1 = N3.frac (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G022082FS06.v.lo = N3.frac (-298624731497) (1099511627776) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G022082FS06.v.hi = N3.frac (-298624731487) (1099511627776) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G022082FS06.d.lo = N3.frac (14858245791) (137438953472) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G022082FS06.d.hi = N3.frac (118865966349) (1099511627776) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G022082C = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G022082S = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge16 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) (549755813888) := hBridge15.trans hBridge14
  have hBridge17 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G022082FS05.c0 = N3.frac (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G022082FS05.c1 = N3.frac (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G022082FS05.s0 = N3.frac (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000) (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G022082FS05.s1 = N3.frac (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G022082FS05.v.lo = N3.frac (-294937320913) (1099511627776) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G022082FS05.v.hi = N3.frac (-294937320905) (1099511627776) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G022082FS05.d.lo = N3.frac (165644214181) (1099511627776) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G022082FS05.d.hi = N3.frac (41411053549) (274877906944) := by simp only [q11LiteralS005G022082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-470820140357727538 : Int) * (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) = (-441193005885155845939812311946485279756210224172925010935094389770149506076546357885848130253212859026528845961603771360978 : Int) * 360410070178863769 * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS05.c1) = N3.frac (-441193005885155845939812311946485279756210224172925010935094389770149506076546357885848130253212859026528845961603771360978) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-441193005885155845939812311946485279756210224172925010935094389770149506076546357885848130253212859026528845961603771360978 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 - (2464326801464041498585566967076156055975414493482732373139447328238739558540189311830151 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) * (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) = (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS05.c1) - q11LiteralS005G022082FS05.c0) = N3.frac (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-470820140357727538 : Int) * (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Int) * (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) = (-932824236918904599939554458060492489747332440393025791250448422641049732427048184120576438012909684022707256408318000000000 : Int) * 360410070178863769 * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS05.s1) = N3.frac (-932824236918904599939554458060492489747332440393025791250448422641049732427048184120576438012909684022707256408318000000000) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-932824236918904599939554458060492489747332440393025791250448422641049732427048184120576438012909684022707256408318000000000 : Int) * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 - (-5559432180428398351496364761911580625726378046949808035431872027029675619611932500000000 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) * (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) = (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 * 6081134166682794786635329622292420540439264229625909887630736372074763566459810688169849 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS05.s1) - q11LiteralS005G022082FS05.s0) = N3.frac (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge59 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge60 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((5 : Nat) : Rat) + 1) = N3.frac (6) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6 : Int) * (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Int) * (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) = (11887650807080783638135371716218650934784272341825433469222416430865860135757781623586624063129866000000000 : Int) * 1 * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 := by decide +kernel
  have hBridge66 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) = N3.frac (11887650807080783638135371716218650934784272341825433469222416430865860135757781623586624063129866000000000) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 ≤ (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G022082FS05.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * (-4312205189 : Int) * (1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 : Int) = (-4040852559711979057073851972575196046947095300365918177185294922043232677222861962723859454493170912573659465471509 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralS005G022082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (-4040852559711979057073851972575196046947095300365918177185294922043232677222861962723859454493170912573659465471509) (1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-294937320913 : Int) * 1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 + (-4040852559711979057073851972575196046947095300365918177185294922043232677222861962723859454493170912573659465471509 : Int) * 1099511627776) * (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 : Int) = (-654496418815066561508848208687633234940682570456159519388803529651887305445814229522756293536199808052036896336567371 : Int) * 1099511627776 * 1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 := by decide +kernel
  have hBridge80 : (q11LiteralS005G022082FS05.v.lo + (q11LiteralS005G022082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-654496418815066561508848208687633234940682570456159519388803529651887305445814229522756293536199808052036896336567371) (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * (-8624410377 : Int) * (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 : Int) = (-8081705118486884764757979657363526306934256573588051638618299101878628610885970123290958422159735148455346026642137 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G022082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (-8081705118486884764757979657363526306934256573588051638618299101878628610885970123290958422159735148455346026642137) (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-294937320905 : Int) * 2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 + (-8081705118486884764757979657363526306934256573588051638618299101878628610885970123290958422159735148455346026642137 : Int) * 1099511627776) * (1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 : Int) = (-327248209398297936112604312945145452110322795285508980097549803566389904220859191580396132190322891980904570098929721 : Int) * 1099511627776 * 2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 := by decide +kernel
  have hBridge90 : (q11LiteralS005G022082FS05.v.hi + (q11LiteralS005G022082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-327248209398297936112604312945145452110322795285508980097549803566389904220859191580396132190322891980904570098929721) (1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 ≤ (11887650807080783638135371716218650934784272341825433469222416430865860135757781623586624063129866000000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1176661047159806696737000396650636572006135959743527055494037642070521202687517859301089308276204636211302704873472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (11887650807080783638135371716218650934784272341825433469222416430865860135757781623586624063129866000000000 : Int) * (-4312205189 : Int) * (1176661047159806696737000396650636572006135959743527055494037642070521202687517859301089308276204636211302704873472 : Int) = (-50060536616517376119681297069454982440973085730477359314604663992479122890979443715194419019551632564526048828125 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 * 549755813888 := by decide +kernel
  have hBridge99 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (-50060536616517376119681297069454982440973085730477359314604663992479122890979443715194419019551632564526048828125) (1176661047159806696737000396650636572006135959743527055494037642070521202687517859301089308276204636211302704873472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1176661047159806696737000396650636572006135959743527055494037642070521202687517859301089308276204636211302704873472 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((165644214181 : Int) * 1176661047159806696737000396650636572006135959743527055494037642070521202687517859301089308276204636211302704873472 + (-50060536616517376119681297069454982440973085730477359314604663992479122890979443715194419019551632564526048828125 : Int) * 1099511627776) * (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 : Int) = (260518775156907160772611562160962322895504903854876812650091264686199603551468569701693713192297047331314400430993461 : Int) * 1099511627776 * 1176661047159806696737000396650636572006135959743527055494037642070521202687517859301089308276204636211302704873472 := by decide +kernel
  have hBridge104 : (q11LiteralS005G022082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (260518775156907160772611562160962322895504903854876812650091264686199603551468569701693713192297047331314400430993461) (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (2353322094319613393474000793301273144012271919487054110988075284141042405375035718602178616552409272422605409746944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (11887650807080783638135371716218650934784272341825433469222416430865860135757781623586624063129866000000000 : Int) * (-8624410377 : Int) * (2353322094319613393474000793301273144012271919487054110988075284141042405375035718602178616552409272422605409746944 : Int) = (-100121073221425718248072766367293390940326395157454452670395428112670729736191445891562879422319452567401837890625 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (-100121073221425718248072766367293390940326395157454452670395428112670729736191445891562879422319452567401837890625) (2353322094319613393474000793301273144012271919487054110988075284141042405375035718602178616552409272422605409746944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (2353322094319613393474000793301273144012271919487054110988075284141042405375035718602178616552409272422605409746944 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (602450456145821028729344203085125924867141611388685852412947272740106855776009143962157725837416773740186984895217664 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((41411053549 : Int) * 2353322094319613393474000793301273144012271919487054110988075284141042405375035718602178616552409272422605409746944 + (-100121073221425718248072766367293390940326395157454452670395428112670729736191445891562879422319452567401837890625 : Int) * 274877906944) * (602450456145821028729344203085125924867141611388685852412947272740106855776009143962157725837416773740186984895217664 : Int) = (65129693800417585364102707626128547840310753943351728034519001934277220742709900846772530892436894761205964998876669 : Int) * 274877906944 * 2353322094319613393474000793301273144012271919487054110988075284141042405375035718602178616552409272422605409746944 := by decide +kernel
  have hBridge114 : (q11LiteralS005G022082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (65129693800417585364102707626128547840310753943351728034519001934277220742709900846772530892436894761205964998876669) (602450456145821028729344203085125924867141611388685852412947272740106855776009143962157725837416773740186984895217664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 : Nat) := by decide +kernel
  have hInt116 : (-298624731497 : Int) * 2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 ≤ (-654496418815066561508848208687633234940682570456159519388803529651887305445814229522756293536199808052036896336567371 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-654496418815066561508848208687633234940682570456159519388803529651887305445814229522756293536199808052036896336567371 : Int) * 1099511627776 < ((-298624731497 : Int) + 1) * 2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G022082FS05.v.lo + (q11LiteralS005G022082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-298624731497) 1099511627776 := root129_rdn_cert (-298624731497 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 : Nat) := by decide +kernel
  have hInt120 : ((-298624731487 : Int) - 1) * 1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 < (-327248209398297936112604312945145452110322795285508980097549803566389904220859191580396132190322891980904570098929721 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-327248209398297936112604312945145452110322795285508980097549803566389904220859191580396132190322891980904570098929721 : Int) * 1099511627776 ≤ (-298624731487 : Int) * 1204900912291642057458688406170251849734283222777371704825894545480213711552018287924315451674833547480373969790435328 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G022082FS05.v.hi + (q11LiteralS005G022082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-298624731487) 1099511627776 := root129_rup_cert (-298624731487 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 : Nat) := by decide +kernel
  have hInt124 : (118865966328 : Int) * 2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 ≤ (260518775156907160772611562160962322895504903854876812650091264686199603551468569701693713192297047331314400430993461 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (260518775156907160772611562160962322895504903854876812650091264686199603551468569701693713192297047331314400430993461 : Int) * 1099511627776 < ((118865966328 : Int) + 1) * 2409801824583284114917376812340503699468566445554743409651789090960427423104036575848630903349667094960747939580870656 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G022082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (118865966328) 1099511627776 := root129_rdn_cert (118865966328 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (602450456145821028729344203085125924867141611388685852412947272740106855776009143962157725837416773740186984895217664 : Nat) := by decide +kernel
  have hInt128 : ((118865966349 : Int) - 1) * 602450456145821028729344203085125924867141611388685852412947272740106855776009143962157725837416773740186984895217664 < (65129693800417585364102707626128547840310753943351728034519001934277220742709900846772530892436894761205964998876669 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (65129693800417585364102707626128547840310753943351728034519001934277220742709900846772530892436894761205964998876669 : Int) * 1099511627776 ≤ (118865966349 : Int) * 602450456145821028729344203085125924867141611388685852412947272740106855776009143962157725837416773740186984895217664 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G022082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (118865966349) 1099511627776 := root129_rup_cert (118865966349 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 = (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 := by decide +kernel
  have hBridge134 : q11LiteralS005G022082FS05.c1 = q11LiteralS005G022082FS06.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 = (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS05.c1) - q11LiteralS005G022082FS05.c0) = q11LiteralS005G022082FS06.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 = (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 := by decide +kernel
  have hBridge142 : q11LiteralS005G022082FS05.s1 = q11LiteralS005G022082FS06.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 = (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS05.s1) - q11LiteralS005G022082FS05.s0) = q11LiteralS005G022082FS06.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-298624731497 : Int) * 1099511627776 = (-298624731497 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G022082FS05.v.lo + (q11LiteralS005G022082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G022082FS06.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-298624731487 : Int) * 1099511627776 = (-298624731487 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G022082FS05.v.hi + (q11LiteralS005G022082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G022082FS06.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (118865966328 : Int) * 137438953472 = (14858245791 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G022082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G022082FS06.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (118865966349 : Int) * 1099511627776 = (118865966349 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G022082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G022082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G022082FS06.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G022082FS07 : FS := ⟨((-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Rat) / 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489), ((236712786709027237139027144493136795336755042839000512301148416608754625408219939412190877044191007866579354092189362290543103039349392303041 : Rat) / 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041), ((-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000 : Rat) / 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489), ((-158166427291261799029393775268078956289487695356370470757774171025735585445844707789128227670421464886067349875200606381932559712972000000000 : Rat) / 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041), ⟨((-292860911823 : Rat) / 1099511627776), ((-292860911811 : Rat) / 1099511627776)⟩, ⟨((32507853099 : Rat) / 274877906944), ((32507853105 : Rat) / 274877906944)⟩⟩
theorem q11LiteralS005G022082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 7 = q11LiteralS005G022082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G022082C q11LiteralS005G022082S 6 q11LiteralS005G022082FS06 q11LiteralS005G022082FS07
    q11LiteralS005G022082FS06_exact ?_
  have hBridge1 : q11LiteralS005G022082FS07.c0 = N3.frac (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := by simp only [q11LiteralS005G022082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G022082FS07.c1 = N3.frac (236712786709027237139027144493136795336755042839000512301148416608754625408219939412190877044191007866579354092189362290543103039349392303041) (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041) := by simp only [q11LiteralS005G022082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G022082FS07.s0 = N3.frac (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := by simp only [q11LiteralS005G022082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G022082FS07.s1 = N3.frac (-158166427291261799029393775268078956289487695356370470757774171025735585445844707789128227670421464886067349875200606381932559712972000000000) (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041) := by simp only [q11LiteralS005G022082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G022082FS07.v.lo = N3.frac (-292860911823) (1099511627776) := by simp only [q11LiteralS005G022082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G022082FS07.v.hi = N3.frac (-292860911811) (1099511627776) := by simp only [q11LiteralS005G022082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G022082FS07.d.lo = N3.frac (32507853099) (274877906944) := by simp only [q11LiteralS005G022082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G022082FS07.d.hi = N3.frac (32507853105) (274877906944) := by simp only [q11LiteralS005G022082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G022082C = N3.frac (-235410070178863769) (360410070178863769) := by simp only [q11LiteralS005G022082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G022082S = N3.frac (272905693500000000) (360410070178863769) := by simp only [q11LiteralS005G022082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G022082FS06.c0 = N3.frac (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G022082FS06.c1 = N3.frac (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G022082FS06.s0 = N3.frac (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000) (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G022082FS06.s1 = N3.frac (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G022082FS06.v.lo = N3.frac (-298624731497) (1099511627776) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G022082FS06.v.hi = N3.frac (-298624731487) (1099511627776) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G022082FS06.d.lo = N3.frac (14858245791) (137438953472) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G022082FS06.d.hi = N3.frac (118865966349) (1099511627776) := by simp only [q11LiteralS005G022082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-470820140357727538 : Int) * (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Int) * (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) = (358434321767810356649502755357377481094768514667985246905475469929452154856982210663833644862636504478110657367185324462797706078698784606082 : Int) * 360410070178863769 * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS06.c1) = N3.frac (358434321767810356649502755357377481094768514667985246905475469929452154856982210663833644862636504478110657367185324462797706078698784606082) (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((358434321767810356649502755357377481094768514667985246905475469929452154856982210663833644862636504478110657367185324462797706078698784606082 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 - (937073349389724287786865786959934027143784715752290742207836743559753802156760486826606676691972904300881 : Int) * 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041) * (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) = (236712786709027237139027144493136795336755042839000512301148416608754625408219939412190877044191007866579354092189362290543103039349392303041 : Int) * 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS06.c1) - q11LiteralS005G022082FS06.c0) = N3.frac (236712786709027237139027144493136795336755042839000512301148416608754625408219939412190877044191007866579354092189362290543103039349392303041) (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-235410070178863769 : Int) * (360410070178863769 : Int) = (-470820140357727538 : Int) * 1 * 360410070178863769 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G022082C) = N3.frac (-470820140357727538) (360410070178863769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-470820140357727538 : Int) * (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000 : Int) * (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) = (99192135839186337533173096585864583635935866658892202982000867114399573643313424291804565646950595879294703956584438831618020502299000000000 : Int) * 360410070178863769 * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS06.s1) = N3.frac (99192135839186337533173096585864583635935866658892202982000867114399573643313424291804565646950595879294703956584438831618020502299000000000) (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((99192135839186337533173096585864583635935866658892202982000867114399573643313424291804565646950595879294703956584438831618020502299000000000 : Int) * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 - (1981275134513463939689228619369775155797378723637572244870402738477643355959630270597770677188311000000000 : Int) * 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041) * (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) = (-158166427291261799029393775268078956289487695356370470757774171025735585445844707789128227670421464886067349875200606381932559712972000000000 : Int) * 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 * 2191701991781232313694433116634630732249721809743953972112457532567011569975908583590927176691972904300881 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS06.s1) - q11LiteralS005G022082FS06.s0) = N3.frac (-158166427291261799029393775268078956289487695356370470757774171025735585445844707789128227670421464886067349875200606381932559712972000000000) (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge59 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hBridge60 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((6 : Nat) : Rat) + 1) = N3.frac (7) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7 : Int) * (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000 : Int) * (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) = (-1474756263287172540062563288739655347372206796906035314865553625791980173026701029826328567564711834759387963667298500000000 : Int) * 1 * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 := by decide +kernel
  have hBridge66 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) = N3.frac (-1474756263287172540062563288739655347372206796906035314865553625791980173026701029826328567564711834759387963667298500000000) (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Int) * 1 < (0 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 := by decide +kernel
  have hBridge70 : q11LiteralS005G022082FS06.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (434258422357607692787651436171984471204576599243713676291747341988256994596555659165755517175278624517247996828328823661162362916831232 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Int) * (-2990227647 : Int) * (434258422357607692787651436171984471204576599243713676291747341988256994596555659165755517175278624517247996828328823661162362916831232 : Int) = (2276453632101316417610155205428652317101219611316372155896625822851827950480336261293446324773629997445450671833185448791531616279383 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralS005G022082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (2276453632101316417610155205428652317101219611316372155896625822851827950480336261293446324773629997445450671833185448791531616279383) (434258422357607692787651436171984471204576599243713676291747341988256994596555659165755517175278624517247996828328823661162362916831232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (434258422357607692787651436171984471204576599243713676291747341988256994596555659165755517175278624517247996828328823661162362916831232 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-298624731497 : Int) * 434258422357607692787651436171984471204576599243713676291747341988256994596555659165755517175278624517247996828328823661162362916831232 + (2276453632101316417610155205428652317101219611316372155896625822851827950480336261293446324773629997445450671833185448791531616279383 : Int) * 1099511627776) * (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 : Int) = (-231334192973487212134014223597435264393633222444132209545425072324973135200960105277144963296197988637532169574601692224504253524103267 : Int) * 1099511627776 * 434258422357607692787651436171984471204576599243713676291747341988256994596555659165755517175278624517247996828328823661162362916831232 := by decide +kernel
  have hBridge80 : (q11LiteralS005G022082FS06.v.lo + (q11LiteralS005G022082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-231334192973487212134014223597435264393633222444132209545425072324973135200960105277144963296197988637532169574601692224504253524103267) (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Int) * (-5980455295 : Int) * (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 : Int) = (4552907264963930602761590995375341901024837884342803609936170647313912172814287669928996085491261326229548416728313820563865118239255 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G022082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (4552907264963930602761590995375341901024837884342803609936170647313912172814287669928996085491261326229548416728313820563865118239255) (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (27141151397350480799228214760749029450286037452732104768234208874266062162284728697859719823454914032327999801770551478822647682301952 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-298624731487 : Int) * 868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 + (4552907264963930602761590995375341901024837884342803609936170647313912172814287669928996085491261326229548416728313820563865118239255 : Int) * 1099511627776) * (27141151397350480799228214760749029450286037452732104768234208874266062162284728697859719823454914032327999801770551478822647682301952 : Int) = (-7229193530150837489993207768641266212316406353140079650345142220961923279159871889758463418946029239700740980702854963178607274425559 : Int) * 1099511627776 * 868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 := by decide +kernel
  have hBridge90 : (q11LiteralS005G022082FS06.v.hi + (q11LiteralS005G022082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-7229193530150837489993207768641266212316406353140079650345142220961923279159871889758463418946029239700740980702854963178607274425559) (27141151397350480799228214760749029450286037452732104768234208874266062162284728697859719823454914032327999801770551478822647682301952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-1474756263287172540062563288739655347372206796906035314865553625791980173026701029826328567564711834759387963667298500000000 : Int) * 1 < (0 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 := by decide +kernel
  have hBridge94 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1696321962334405049951763422546814340642877340795756548014638054641628885142795543616232488965932127020499987610659467426415480143872 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-1474756263287172540062563288739655347372206796906035314865553625791980173026701029826328567564711834759387963667298500000000 : Int) * (-2990227647 : Int) * (1696321962334405049951763422546814340642877340795756548014638054641628885142795543616232488965932127020499987610659467426415480143872 : Int) = (17226003715108259491227702561236567206889693607459925233083314608610435094766738627304919106398081210490693288113232361334490234375 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 * 549755813888 := by decide +kernel
  have hBridge99 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (17226003715108259491227702561236567206889693607459925233083314608610435094766738627304919106398081210490693288113232361334490234375) (1696321962334405049951763422546814340642877340795756548014638054641628885142795543616232488965932127020499987610659467426415480143872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1696321962334405049951763422546814340642877340795756548014638054641628885142795543616232488965932127020499987610659467426415480143872 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (108564605589401923196912859042996117801144149810928419072936835497064248649138914791438879293819656129311999207082205915290590729207808 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((14858245791 : Int) * 1696321962334405049951763422546814340642877340795756548014638054641628885142795543616232488965932127020499987610659467426415480143872 + (17226003715108259491227702561236567206889693607459925233083314608610435094766738627304919106398081210490693288113232361334490234375 : Int) * 137438953472) * (108564605589401923196912859042996117801144149810928419072936835497064248649138914791438879293819656129311999207082205915290590729207808 : Int) = (12839162992381163680736292260957512291357007846496926069452204608060306811528413566202292788902523307917979147632443537842396230071799 : Int) * 137438953472 * 1696321962334405049951763422546814340642877340795756548014638054641628885142795543616232488965932127020499987610659467426415480143872 := by decide +kernel
  have hBridge104 : (q11LiteralS005G022082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (12839162992381163680736292260957512291357007846496926069452204608060306811528413566202292788902523307917979147632443537842396230071799) (108564605589401923196912859042996117801144149810928419072936835497064248649138914791438879293819656129311999207082205915290590729207808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (3392643924668810099903526845093628681285754681591513096029276109283257770285591087232464977931864254040999975221318934852830960287744 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-1474756263287172540062563288739655347372206796906035314865553625791980173026701029826328567564711834759387963667298500000000 : Int) * (-5980455295 : Int) * (3392643924668810099903526845093628681285754681591513096029276109283257770285591087232464977931864254040999975221318934852830960287744 : Int) = (34452007435977285635920922857092522260418665915592533266580829665914439040283399805495389110555258388031042180755323955744365234375 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (34452007435977285635920922857092522260418665915592533266580829665914439040283399805495389110555258388031042180755323955744365234375) (3392643924668810099903526845093628681285754681591513096029276109283257770285591087232464977931864254040999975221318934852830960287744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (3392643924668810099903526845093628681285754681591513096029276109283257770285591087232464977931864254040999975221318934852830960287744 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((118865966349 : Int) * 3392643924668810099903526845093628681285754681591513096029276109283257770285591087232464977931864254040999975221318934852830960287744 + (34452007435977285635920922857092522260418665915592533266580829665914439040283399805495389110555258388031042180755323955744365234375 : Int) * 1099511627776) * (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 : Int) = (102713303957112206551227128902155749118235941131420778368622636909768809509599526983462307294406723466025148365820556274003307939864661 : Int) * 1099511627776 * 3392643924668810099903526845093628681285754681591513096029276109283257770285591087232464977931864254040999975221318934852830960287744 := by decide +kernel
  have hBridge114 : (q11LiteralS005G022082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (102713303957112206551227128902155749118235941131420778368622636909768809509599526983462307294406723466025148365820556274003307939864661) (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 : Nat) := by decide +kernel
  have hInt116 : (-292860911823 : Int) * 868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 ≤ (-231334192973487212134014223597435264393633222444132209545425072324973135200960105277144963296197988637532169574601692224504253524103267 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-231334192973487212134014223597435264393633222444132209545425072324973135200960105277144963296197988637532169574601692224504253524103267 : Int) * 1099511627776 < ((-292860911823 : Int) + 1) * 868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G022082FS06.v.lo + (q11LiteralS005G022082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-292860911823) 1099511627776 := root129_rdn_cert (-292860911823 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (27141151397350480799228214760749029450286037452732104768234208874266062162284728697859719823454914032327999801770551478822647682301952 : Nat) := by decide +kernel
  have hInt120 : ((-292860911811 : Int) - 1) * 27141151397350480799228214760749029450286037452732104768234208874266062162284728697859719823454914032327999801770551478822647682301952 < (-7229193530150837489993207768641266212316406353140079650345142220961923279159871889758463418946029239700740980702854963178607274425559 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-7229193530150837489993207768641266212316406353140079650345142220961923279159871889758463418946029239700740980702854963178607274425559 : Int) * 1099511627776 ≤ (-292860911811 : Int) * 27141151397350480799228214760749029450286037452732104768234208874266062162284728697859719823454914032327999801770551478822647682301952 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G022082FS06.v.hi + (q11LiteralS005G022082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-292860911811) 1099511627776 := root129_rup_cert (-292860911811 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (108564605589401923196912859042996117801144149810928419072936835497064248649138914791438879293819656129311999207082205915290590729207808 : Nat) := by decide +kernel
  have hInt124 : (130031412396 : Int) * 108564605589401923196912859042996117801144149810928419072936835497064248649138914791438879293819656129311999207082205915290590729207808 ≤ (12839162992381163680736292260957512291357007846496926069452204608060306811528413566202292788902523307917979147632443537842396230071799 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (12839162992381163680736292260957512291357007846496926069452204608060306811528413566202292788902523307917979147632443537842396230071799 : Int) * 1099511627776 < ((130031412396 : Int) + 1) * 108564605589401923196912859042996117801144149810928419072936835497064248649138914791438879293819656129311999207082205915290590729207808 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G022082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (130031412396) 1099511627776 := root129_rdn_cert (130031412396 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 : Nat) := by decide +kernel
  have hInt128 : ((130031412420 : Int) - 1) * 868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 < (102713303957112206551227128902155749118235941131420778368622636909768809509599526983462307294406723466025148365820556274003307939864661 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (102713303957112206551227128902155749118235941131420778368622636909768809509599526983462307294406723466025148365820556274003307939864661 : Int) * 1099511627776 ≤ (130031412420 : Int) * 868516844715215385575302872343968942409153198487427352583494683976513989193111318331511034350557249034495993656657647322324725833662464 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G022082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (130031412420) 1099511627776 := root129_rup_cert (130031412420 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 = (-761297767541280584518037266822398661710059298142919001610256271853615147342103435944001331338647073061942922980801885680489 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 := by decide +kernel
  have hBridge134 : q11LiteralS005G022082FS06.c1 = q11LiteralS005G022082FS07.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (236712786709027237139027144493136795336755042839000512301148416608754625408219939412190877044191007866579354092189362290543103039349392303041 : Int) * 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 = (236712786709027237139027144493136795336755042839000512301148416608754625408219939412190877044191007866579354092189362290543103039349392303041 : Int) * 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS06.c1) - q11LiteralS005G022082FS06.c0) = q11LiteralS005G022082FS07.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 = (-210679466183881791437509041248522192481743828129433616409364803684568596146671575689475509652101690679912566238185500000000 : Int) * 789911468669029441639670833268582048193960143623760225258133399599058965753203045398105163576981111904839047980801885680489 := by decide +kernel
  have hBridge142 : q11LiteralS005G022082FS06.s1 = q11LiteralS005G022082FS07.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-158166427291261799029393775268078956289487695356370470757774171025735585445844707789128227670421464886067349875200606381932559712972000000000 : Int) * 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 = (-158166427291261799029393775268078956289487695356370470757774171025735585445844707789128227670421464886067349875200606381932559712972000000000 : Int) * 284692047858094250355882699298925049948117723366360830772826698460793551538310287784004080394324407946041237938604447734455103039349392303041 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G022082C) * q11LiteralS005G022082FS06.s1) - q11LiteralS005G022082FS06.s0) = q11LiteralS005G022082FS07.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-292860911823 : Int) * 1099511627776 = (-292860911823 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G022082FS06.v.lo + (q11LiteralS005G022082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G022082FS07.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-292860911811 : Int) * 1099511627776 = (-292860911811 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G022082FS06.v.hi + (q11LiteralS005G022082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G022082FS07.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (130031412396 : Int) * 274877906944 = (32507853099 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G022082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G022082FS07.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (130031412420 : Int) * 274877906944 = (32507853105 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G022082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G022082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G022082FS07.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩

end Li2Lean.P0.Q11Data
end
