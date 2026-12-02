/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.Edges08_08
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.Endpoint0.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import N3IntBridge

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeEndpoint0082PE : List EV := [q11EdgeEndpoint0082P00, q11EdgeEndpoint0082P01, q11EdgeEndpoint0082P02, q11EdgeEndpoint0082P03, q11EdgeEndpoint0082P04, q11EdgeEndpoint0082P05, q11EdgeEndpoint0082P06, q11EdgeEndpoint0082P07, q11EdgeEndpoint0082P08]
def q11EdgeEndpoint0082FE : List EV := [q11EdgeEndpoint0082F00, q11EdgeEndpoint0082F01, q11EdgeEndpoint0082F02, q11EdgeEndpoint0082F03, q11EdgeEndpoint0082F04]
theorem q11EdgeEndpoint0082PE_exact : q11PEdges q11EdgeEndpoint0082X q11EdgeEndpoint0082Y = q11EdgeEndpoint0082PE := by
  change [edge (q11EdgeEndpoint0082X - pinnedEdge 0) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X - pinnedEdge 1) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X - pinnedEdge 2) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X - pinnedEdge 3) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X - pinnedEdge 4) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X - pinnedEdge 5) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X - pinnedEdge 6) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X - pinnedEdge 7) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X - pinnedEdge 8) q11EdgeEndpoint0082Y] = q11EdgeEndpoint0082PE
  rw [q11EdgeEndpoint0082P00_exact, q11EdgeEndpoint0082P01_exact, q11EdgeEndpoint0082P02_exact, q11EdgeEndpoint0082P03_exact, q11EdgeEndpoint0082P04_exact, q11EdgeEndpoint0082P05_exact, q11EdgeEndpoint0082P06_exact, q11EdgeEndpoint0082P07_exact, q11EdgeEndpoint0082P08_exact]
  rfl
theorem q11EdgeEndpoint0082FE_exact : q11FEdges q11EdgeEndpoint0082X q11EdgeEndpoint0082Y = q11EdgeEndpoint0082FE := by
  change [edge (q11EdgeEndpoint0082X + frequencyEdge 0) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X + frequencyEdge 1) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X + frequencyEdge 2) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X + frequencyEdge 3) q11EdgeEndpoint0082Y, edge (q11EdgeEndpoint0082X + frequencyEdge 4) q11EdgeEndpoint0082Y] = q11EdgeEndpoint0082FE
  rw [q11EdgeEndpoint0082F00_exact, q11EdgeEndpoint0082F01_exact, q11EdgeEndpoint0082F02_exact, q11EdgeEndpoint0082F03_exact, q11EdgeEndpoint0082F04_exact]
  rfl
def q11EdgeEndpoint0082W : QI := ⟨((-6758598077789034148193269520911967 : Rat) / 1006632960000000000000000000000000), ((-1689649516469527781314302574488787 : Rat) / 251658240000000000000000000000000)⟩
def q11EdgeEndpoint0082D : QI := ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩
theorem q11EdgeEndpoint0082WCore_exact : q11WIcore q11EdgeEndpoint0082X q11EdgeEndpoint0082PE q11EdgeEndpoint0082FE q11EdgeEndpoint0082E0 q11EdgeEndpoint0082E2 q11LiteralEndpoint0082FS48 = q11EdgeEndpoint0082W := by
  exact q11WICore082_exact q11EdgeEndpoint0082X q11EdgeEndpoint0082PE q11EdgeEndpoint0082FE q11EdgeEndpoint0082E0 q11EdgeEndpoint0082E2 q11LiteralEndpoint0082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeEndpoint0082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have he1 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div]
      have he2 : (QI.pt ((0 : Rat))).lo = N3.frac (0) 1 := by simpa only [QI.pt] using he1
      have he3 : (QI.pt ((0 : Rat))).hi = N3.frac (0) 1 := by simpa only [QI.pt] using he1
      have he4 : (1 / 2 : Rat) = N3.frac (1) 2 := by simp only [div_one, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he5 : (2 : Rat) = N3.frac (2) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, div_one]
      have he6 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he7 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he8 : (28 : Int) * 750000000000 = (7 : Int) * 3000000000000 := by decide +kernel
      have he9 : N3.frac 28 3000000000000 = N3.frac (7) 750000000000 := N3.eq he6 he7 he8
      have he10 : (28 : Rat) / 3000000000000 = N3.frac (7) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he9
      have he11 : (1 : Rat) / 8 = N3.frac (1) 8 := by simp only [div_one, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he12 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he13 : (1 : Int) ≠ 0 := by decide +kernel
      have he14 : (8 : Int) ≠ 0 := by decide +kernel
      have he15 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he16 : (7 : Int) * (8) * 93750000000 = (7 : Int) * 750000000000 * (1) := by decide +kernel
      have he17 : N3.frac (7) 750000000000 / N3.frac (1) 8 = N3.frac (7) 93750000000 := N3.div he12 he13 he14 he15 he16
      have he18 : (((28 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (7) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he10 he11).trans he17
      have he19 : q11RhoPQ 0 = N3.frac (7) 93750000000 := by change (((28 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he18
      have he20 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he21 : (1 : Int) ≠ 0 := by decide +kernel
      have he22 : (0 : Int) * 1 = (0 : Int) * 3000000000000 := by decide +kernel
      have he23 : N3.frac 0 3000000000000 = N3.frac (0) 1 := N3.eq he20 he21 he22
      have he24 : (0 : Rat) / 3000000000000 = N3.frac (0) 1 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he23
      have he25 : (1 : Int) ≠ 0 := by decide +kernel
      have he26 : (1 : Int) ≠ 0 := by decide +kernel
      have he27 : (8 : Int) ≠ 0 := by decide +kernel
      have he28 : (1 : Int) ≠ 0 := by decide +kernel
      have he29 : (0 : Int) * (8) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he30 : N3.frac (0) 1 / N3.frac (1) 8 = N3.frac (0) 1 := N3.div he25 he26 he27 he28 he29
      have he31 : (((0 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x / y) he24 he11).trans he30
      have he32 : q11RhoPQ 1 = N3.frac (0) 1 := by change (((0 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he31
      have he33 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he34 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have he35 : (107702656325 : Int) * 120000000000 = (4308106253 : Int) * 3000000000000 := by decide +kernel
      have he36 : N3.frac 107702656325 3000000000000 = N3.frac (4308106253) 120000000000 := N3.eq he33 he34 he35
      have he37 : (107702656325 : Rat) / 3000000000000 = N3.frac (4308106253) 120000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he36
      have he38 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have he39 : (1 : Int) ≠ 0 := by decide +kernel
      have he40 : (8 : Int) ≠ 0 := by decide +kernel
      have he41 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he42 : (4308106253 : Int) * (8) * 15000000000 = (4308106253 : Int) * 120000000000 * (1) := by decide +kernel
      have he43 : N3.frac (4308106253) 120000000000 / N3.frac (1) 8 = N3.frac (4308106253) 15000000000 := N3.div he38 he39 he40 he41 he42
      have he44 : (((107702656325 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (4308106253) 15000000000 := (congrArg₂ (fun x y : Rat => x / y) he37 he11).trans he43
      have he45 : q11RhoPQ 2 = N3.frac (4308106253) 15000000000 := by change (((107702656325 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he44
      have he46 : (206939134529 : Rat) / 3000000000000 = N3.frac (206939134529) 3000000000000 := by simp only [zero_div, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he47 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he48 : (1 : Int) ≠ 0 := by decide +kernel
      have he49 : (8 : Int) ≠ 0 := by decide +kernel
      have he50 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he51 : (206939134529 : Int) * (8) * 375000000000 = (206939134529 : Int) * 3000000000000 * (1) := by decide +kernel
      have he52 : N3.frac (206939134529) 3000000000000 / N3.frac (1) 8 = N3.frac (206939134529) 375000000000 := N3.div he47 he48 he49 he50 he51
      have he53 : (((206939134529 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (206939134529) 375000000000 := (congrArg₂ (fun x y : Rat => x / y) he46 he11).trans he52
      have he54 : q11RhoPQ 3 = N3.frac (206939134529) 375000000000 := by change (((206939134529 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he53
      have he55 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he56 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have he57 : (260854191850 : Int) * 60000000000 = (5217083837 : Int) * 3000000000000 := by decide +kernel
      have he58 : N3.frac 260854191850 3000000000000 = N3.frac (5217083837) 60000000000 := N3.eq he55 he56 he57
      have he59 : (260854191850 : Rat) / 3000000000000 = N3.frac (5217083837) 60000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he58
      have he60 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have he61 : (1 : Int) ≠ 0 := by decide +kernel
      have he62 : (8 : Int) ≠ 0 := by decide +kernel
      have he63 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he64 : (5217083837 : Int) * (8) * 7500000000 = (5217083837 : Int) * 60000000000 * (1) := by decide +kernel
      have he65 : N3.frac (5217083837) 60000000000 / N3.frac (1) 8 = N3.frac (5217083837) 7500000000 := N3.div he60 he61 he62 he63 he64
      have he66 : (((260854191850 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (5217083837) 7500000000 := (congrArg₂ (fun x y : Rat => x / y) he59 he11).trans he65
      have he67 : q11RhoPQ 4 = N3.frac (5217083837) 7500000000 := by change (((260854191850 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he66
      have he68 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he69 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he70 : (321658806124 : Int) * 750000000000 = (80414701531 : Int) * 3000000000000 := by decide +kernel
      have he71 : N3.frac 321658806124 3000000000000 = N3.frac (80414701531) 750000000000 := N3.eq he68 he69 he70
      have he72 : (321658806124 : Rat) / 3000000000000 = N3.frac (80414701531) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he71
      have he73 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he74 : (1 : Int) ≠ 0 := by decide +kernel
      have he75 : (8 : Int) ≠ 0 := by decide +kernel
      have he76 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he77 : (80414701531 : Int) * (8) * 93750000000 = (80414701531 : Int) * 750000000000 * (1) := by decide +kernel
      have he78 : N3.frac (80414701531) 750000000000 / N3.frac (1) 8 = N3.frac (80414701531) 93750000000 := N3.div he73 he74 he75 he76 he77
      have he79 : (((321658806124 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (80414701531) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he72 he11).trans he78
      have he80 : q11RhoPQ 5 = N3.frac (80414701531) 93750000000 := by change (((321658806124 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he79
      have he81 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he82 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he83 : (374999999996 : Int) * 750000000000 = (93749999999 : Int) * 3000000000000 := by decide +kernel
      have he84 : N3.frac 374999999996 3000000000000 = N3.frac (93749999999) 750000000000 := N3.eq he81 he82 he83
      have he85 : (374999999996 : Rat) / 3000000000000 = N3.frac (93749999999) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he84
      have he86 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he87 : (1 : Int) ≠ 0 := by decide +kernel
      have he88 : (8 : Int) ≠ 0 := by decide +kernel
      have he89 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he90 : (93749999999 : Int) * (8) * 93750000000 = (93749999999 : Int) * 750000000000 * (1) := by decide +kernel
      have he91 : N3.frac (93749999999) 750000000000 / N3.frac (1) 8 = N3.frac (93749999999) 93750000000 := N3.div he86 he87 he88 he89 he90
      have he92 : (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (93749999999) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he85 he11).trans he91
      have he93 : q11RhoPQ 6 = N3.frac (93749999999) 93750000000 := by change (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he92
      have he94 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he95 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he96 : (374999999996 : Int) * 750000000000 = (93749999999 : Int) * 3000000000000 := by decide +kernel
      have he97 : N3.frac 374999999996 3000000000000 = N3.frac (93749999999) 750000000000 := N3.eq he94 he95 he96
      have he98 : q11RhoPQ 7 = N3.frac (93749999999) 93750000000 := by change (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he92
      have he99 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he100 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he101 : (2334546252656 : Int) * 187500000000 = (145909140791 : Int) * 3000000000000 := by decide +kernel
      have he102 : N3.frac 2334546252656 3000000000000 = N3.frac (145909140791) 187500000000 := N3.eq he99 he100 he101
      have he103 : (2334546252656 : Rat) / 3000000000000 = N3.frac (145909140791) 187500000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he102
      have he104 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, div_one]
      have he105 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he106 : (1 : Int) ≠ 0 := by decide +kernel
      have he107 : (1 : Int) ≠ 0 := by decide +kernel
      have he108 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he109 : (145909140791 : Int) * (1) * 187500000000 = (145909140791 : Int) * 187500000000 * (1) := by decide +kernel
      have he110 : N3.frac (145909140791) 187500000000 / N3.frac (1) 1 = N3.frac (145909140791) 187500000000 := N3.div he105 he106 he107 he108 he109
      have he111 : (((2334546252656 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (145909140791) 187500000000 := (congrArg₂ (fun x y : Rat => x / y) he103 he104).trans he110
      have he112 : q11RhoFQ 0 = N3.frac (145909140791) 187500000000 := by change (((2334546252656 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he111
      have he113 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he114 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he115 : (652078675810 : Int) * 300000000000 = (65207867581 : Int) * 3000000000000 := by decide +kernel
      have he116 : N3.frac 652078675810 3000000000000 = N3.frac (65207867581) 300000000000 := N3.eq he113 he114 he115
      have he117 : (652078675810 : Rat) / 3000000000000 = N3.frac (65207867581) 300000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he116
      have he118 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he119 : (1 : Int) ≠ 0 := by decide +kernel
      have he120 : (1 : Int) ≠ 0 := by decide +kernel
      have he121 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he122 : (65207867581 : Int) * (1) * 300000000000 = (65207867581 : Int) * 300000000000 * (1) := by decide +kernel
      have he123 : N3.frac (65207867581) 300000000000 / N3.frac (1) 1 = N3.frac (65207867581) 300000000000 := N3.div he118 he119 he120 he121 he122
      have he124 : (((652078675810 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (65207867581) 300000000000 := (congrArg₂ (fun x y : Rat => x / y) he117 he104).trans he123
      have he125 : q11RhoFQ 1 = N3.frac (65207867581) 300000000000 := by change (((652078675810 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he124
      have he126 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he127 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he128 : (13375071534 : Int) * 500000000000 = (2229178589 : Int) * 3000000000000 := by decide +kernel
      have he129 : N3.frac 13375071534 3000000000000 = N3.frac (2229178589) 500000000000 := N3.eq he126 he127 he128
      have he130 : (13375071534 : Rat) / 3000000000000 = N3.frac (2229178589) 500000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he129
      have he131 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he132 : (1 : Int) ≠ 0 := by decide +kernel
      have he133 : (1 : Int) ≠ 0 := by decide +kernel
      have he134 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he135 : (2229178589 : Int) * (1) * 500000000000 = (2229178589 : Int) * 500000000000 * (1) := by decide +kernel
      have he136 : N3.frac (2229178589) 500000000000 / N3.frac (1) 1 = N3.frac (2229178589) 500000000000 := N3.div he131 he132 he133 he134 he135
      have he137 : (((13375071534 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (2229178589) 500000000000 := (congrArg₂ (fun x y : Rat => x / y) he130 he104).trans he136
      have he138 : q11RhoFQ 2 = N3.frac (2229178589) 500000000000 := by change (((13375071534 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he137
      have he139 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he140 : (1 : Int) ≠ 0 := by decide +kernel
      have he141 : (0 : Int) * 1 = (0 : Int) * 3000000000000 := by decide +kernel
      have he142 : N3.frac 0 3000000000000 = N3.frac (0) 1 := N3.eq he139 he140 he141
      have he143 : (1 : Int) ≠ 0 := by decide +kernel
      have he144 : (1 : Int) ≠ 0 := by decide +kernel
      have he145 : (1 : Int) ≠ 0 := by decide +kernel
      have he146 : (1 : Int) ≠ 0 := by decide +kernel
      have he147 : (0 : Int) * (1) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he148 : N3.frac (0) 1 / N3.frac (1) 1 = N3.frac (0) 1 := N3.div he143 he144 he145 he146 he147
      have he149 : (((0 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x / y) he24 he104).trans he148
      have he150 : q11RhoFQ 3 = N3.frac (0) 1 := by change (((0 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he149
      have he151 : (q11EdgeGlobals082L11).lo = N3.frac (1257187716482548928405104471) 524288000000000000000000000 := by simp only [q11EdgeGlobals082L11, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he152 : (q11EdgeGlobals082L11).hi = N3.frac (157148464642155793327314923) 65536000000000000000000000 := by simp only [q11EdgeGlobals082L11, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he153 : (q11EdgeGlobals082L2).lo = N3.frac (693147180559945309417) 1000000000000000000000 := by simp only [q11EdgeGlobals082L2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he154 : (q11EdgeGlobals082L2).hi = N3.frac (346573590279972654709) 500000000000000000000 := by simp only [q11EdgeGlobals082L2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he155 : (q11EdgeGlobals082MLC).lo = N3.frac (4462013570425458314171) 51539607552000000000000 := by simp only [q11EdgeGlobals082MLC, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he156 : (q11EdgeGlobals082MLC).hi = N3.frac (8924027140935469454039) 103079215104000000000000 := by simp only [q11EdgeGlobals082MLC, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he157 : q11EdgeEndpoint0082X = N3.frac (1504) 625 := by simp only [q11EdgeEndpoint0082X, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he158 : q11EdgeEndpoint0082Xp = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082Xp, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he159 : q11EdgeEndpoint0082Yp = N3.frac (229) 200 := by simp only [q11EdgeEndpoint0082Yp, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he160 : (q11LiteralEndpoint0082FS48.v).lo = N3.frac (704348654341) 1099511627776 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he161 : (q11LiteralEndpoint0082FS48.v).hi = N3.frac (704348654393) 1099511627776 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he162 : (q11EdgeEndpoint0082P00.g).lo = N3.frac (-137256332581) 274877906944 := by simp only [q11EdgeEndpoint0082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he163 : (q11EdgeEndpoint0082P00.g).hi = N3.frac (-34314083145) 68719476736 := by simp only [q11EdgeEndpoint0082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he164 : (q11EdgeEndpoint0082P01.g).lo = N3.frac (-650576200379) 1099511627776 := by simp only [q11EdgeEndpoint0082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he165 : (q11EdgeEndpoint0082P01.g).hi = N3.frac (-81322025047) 137438953472 := by simp only [q11EdgeEndpoint0082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he166 : (q11EdgeEndpoint0082P02.g).lo = N3.frac (-371832284025) 549755813888 := by simp only [q11EdgeEndpoint0082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he167 : (q11EdgeEndpoint0082P02.g).hi = N3.frac (-743664568047) 1099511627776 := by simp only [q11EdgeEndpoint0082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he168 : (q11EdgeEndpoint0082P03.g).lo = N3.frac (-827734786081) 1099511627776 := by simp only [q11EdgeEndpoint0082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he169 : (q11EdgeEndpoint0082P03.g).hi = N3.frac (-827734786075) 1099511627776 := by simp only [q11EdgeEndpoint0082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he170 : (q11EdgeEndpoint0082P04.g).lo = N3.frac (-225538262047) 274877906944 := by simp only [q11EdgeEndpoint0082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he171 : (q11EdgeEndpoint0082P04.g).hi = N3.frac (-225538261739) 274877906944 := by simp only [q11EdgeEndpoint0082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he172 : (q11EdgeEndpoint0082P05.g).lo = N3.frac (-966189630311) 1099511627776 := by simp only [q11EdgeEndpoint0082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he173 : (q11EdgeEndpoint0082P05.g).hi = N3.frac (-241547407577) 274877906944 := by simp only [q11EdgeEndpoint0082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he174 : (q11EdgeEndpoint0082P06.g).lo = N3.frac (-509497657479) 549755813888 := by simp only [q11EdgeEndpoint0082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he175 : (q11EdgeEndpoint0082P06.g).hi = N3.frac (-254748828739) 274877906944 := by simp only [q11EdgeEndpoint0082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he176 : (q11EdgeEndpoint0082P07.g).lo = N3.frac (-529784686439) 549755813888 := by simp only [q11EdgeEndpoint0082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he177 : (q11EdgeEndpoint0082P07.g).hi = N3.frac (-264892343219) 274877906944 := by simp only [q11EdgeEndpoint0082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he178 : (q11EdgeEndpoint0082P08.g).lo = N3.frac (-1086714978099) 1099511627776 := by simp only [q11EdgeEndpoint0082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he179 : (q11EdgeEndpoint0082P08.g).hi = N3.frac (-1086714976119) 1099511627776 := by simp only [q11EdgeEndpoint0082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he180 : (q11EdgeEndpoint0082F00.g).lo = N3.frac (213835597385) 1099511627776 := by simp only [q11EdgeEndpoint0082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he181 : (q11EdgeEndpoint0082F00.g).hi = N3.frac (53458899347) 274877906944 := by simp only [q11EdgeEndpoint0082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he182 : (q11EdgeEndpoint0082F01.g).lo = N3.frac (389371167533) 274877906944 := by simp only [q11EdgeEndpoint0082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he183 : (q11EdgeEndpoint0082F01.g).hi = N3.frac (1557484670137) 1099511627776 := by simp only [q11EdgeEndpoint0082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he184 : (q11EdgeEndpoint0082F02.g).lo = N3.frac (398219442959) 137438953472 := by simp only [q11EdgeEndpoint0082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he185 : (q11EdgeEndpoint0082F02.g).hi = N3.frac (1592877771889) 549755813888 := by simp only [q11EdgeEndpoint0082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he186 : (q11EdgeEndpoint0082F03.g).lo = N3.frac (5039701744737) 1099511627776 := by simp only [q11EdgeEndpoint0082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he187 : (q11EdgeEndpoint0082F03.g).hi = N3.frac (629962718093) 137438953472 := by simp only [q11EdgeEndpoint0082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he188 : (q11EdgeEndpoint0082F04.g).lo = N3.frac (7080703638679) 1099511627776 := by simp only [q11EdgeEndpoint0082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he189 : (q11EdgeEndpoint0082F04.g).hi = N3.frac (7080703638901) 1099511627776 := by simp only [q11EdgeEndpoint0082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he190 : (q11EdgeEndpoint0082E0.g).lo = N3.frac (-322446633507) 1099511627776 := by simp only [q11EdgeEndpoint0082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he191 : (q11EdgeEndpoint0082E0.g).hi = N3.frac (-322446633255) 1099511627776 := by simp only [q11EdgeEndpoint0082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he192 : (q11EdgeEndpoint0082E2.g).lo = N3.frac (-424592701219) 549755813888 := by simp only [q11EdgeEndpoint0082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he193 : (q11EdgeEndpoint0082E2.g).hi = N3.frac (-424592701215) 549755813888 := by simp only [q11EdgeEndpoint0082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he194 : (0 : Int) < 625 := by decide +kernel
      have he195 : (0 : Int) < 1 := by decide +kernel
      have he196 : (0 : Int) * 625 ≤ (1504 : Int) * 1 := by decide +kernel
      have he197 : (0 : Rat) ≤ q11EdgeEndpoint0082X := by rw [he157] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he195 he194 he196)
      have he198 : (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)).lo = (q11EdgeEndpoint0082X) * ((q11EdgeGlobals082L11).lo) := by simp only [QI.smul, if_pos he197]
      have he199 : (625 : Int) ≠ 0 := by decide +kernel
      have he200 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he201 : (10240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he202 : (1504 : Int) * (1257187716482548928405104471) * 10240000000000000000000000000 = (59087822674679799635039910137 : Int) * 625 * (524288000000000000000000000) := by decide +kernel
      have he203 : N3.frac (1504) 625 * N3.frac (1257187716482548928405104471) 524288000000000000000000000 = N3.frac (59087822674679799635039910137) 10240000000000000000000000000 := N3.mul he199 he200 he201 he202
      have he204 : (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)).lo = N3.frac (59087822674679799635039910137) 10240000000000000000000000000 := he198.trans ((congrArg₂ (fun x y : Rat => x * y) he157 he151).trans he203)
      have he205 : (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)).hi = (q11EdgeEndpoint0082X) * ((q11EdgeGlobals082L11).hi) := by simp only [QI.smul, if_pos he197]
      have he206 : (625 : Int) ≠ 0 := by decide +kernel
      have he207 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he208 : (1280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he209 : (1504 : Int) * (157148464642155793327314923) * 1280000000000000000000000000 = (7385977838181322286383801381 : Int) * 625 * (65536000000000000000000000) := by decide +kernel
      have he210 : N3.frac (1504) 625 * N3.frac (157148464642155793327314923) 65536000000000000000000000 = N3.frac (7385977838181322286383801381) 1280000000000000000000000000 := N3.mul he206 he207 he208 he209
      have he211 : (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)).hi = N3.frac (7385977838181322286383801381) 1280000000000000000000000000 := he205.trans ((congrArg₂ (fun x y : Rat => x * y) he157 he152).trans he210)
      have he212 : (QI.pt ((1 / 2 : Rat))).lo = N3.frac (1) 2 := by simpa only [QI.pt] using he4
      have he213 : (QI.pt ((1 / 2 : Rat))).hi = N3.frac (1) 2 := by simpa only [QI.pt] using he4
      have he214 : (0 : Int) < 2 := by decide +kernel
      have he215 : (0 : Int) < 1 := by decide +kernel
      have he216 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
      have he217 : (0 : Rat) ≤ (1 / 2 : Rat) := by rw [he4] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he215 he214 he216)
      have he218 : (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)).lo = ((1 / 2 : Rat)) * ((q11EdgeGlobals082L2).lo) := by simp only [QI.smul, if_pos he217]
      have he219 : (2 : Int) ≠ 0 := by decide +kernel
      have he220 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he221 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he222 : (1 : Int) * (693147180559945309417) * 2000000000000000000000 = (693147180559945309417 : Int) * 2 * (1000000000000000000000) := by decide +kernel
      have he223 : N3.frac (1) 2 * N3.frac (693147180559945309417) 1000000000000000000000 = N3.frac (693147180559945309417) 2000000000000000000000 := N3.mul he219 he220 he221 he222
      have he224 : (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)).lo = N3.frac (693147180559945309417) 2000000000000000000000 := he218.trans ((congrArg₂ (fun x y : Rat => x * y) he4 he153).trans he223)
      have he225 : (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)).hi = ((1 / 2 : Rat)) * ((q11EdgeGlobals082L2).hi) := by simp only [QI.smul, if_pos he217]
      have he226 : (2 : Int) ≠ 0 := by decide +kernel
      have he227 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he228 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he229 : (1 : Int) * (346573590279972654709) * 1000000000000000000000 = (346573590279972654709 : Int) * 2 * (500000000000000000000) := by decide +kernel
      have he230 : N3.frac (1) 2 * N3.frac (346573590279972654709) 500000000000000000000 = N3.frac (346573590279972654709) 1000000000000000000000 := N3.mul he226 he227 he228 he229
      have he231 : (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)).hi = N3.frac (346573590279972654709) 1000000000000000000000 := he225.trans ((congrArg₂ (fun x y : Rat => x * y) he4 he154).trans he230)
      have he232 : (2 : Int) ≠ 0 := by decide +kernel
      have he233 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he234 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he235 : ((1 : Int) * 2000000000000000000000 + (693147180559945309417 : Int) * 2) * 2000000000000000000000 = (1693147180559945309417 : Int) * 2 * 2000000000000000000000 := by decide +kernel
      have he236 : N3.frac (1) 2 + N3.frac (693147180559945309417) 2000000000000000000000 = N3.frac (1693147180559945309417) 2000000000000000000000 := N3.add he232 he233 he234 he235
      have he237 : (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))).lo = N3.frac (1693147180559945309417) 2000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he212 he224).trans he236
      have he238 : (2 : Int) ≠ 0 := by decide +kernel
      have he239 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he240 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he241 : ((1 : Int) * 1000000000000000000000 + (346573590279972654709 : Int) * 2) * 1000000000000000000000 = (846573590279972654709 : Int) * 2 * 1000000000000000000000 := by decide +kernel
      have he242 : N3.frac (1) 2 + N3.frac (346573590279972654709) 1000000000000000000000 = N3.frac (846573590279972654709) 1000000000000000000000 := N3.add he238 he239 he240 he241
      have he243 : (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))).hi = N3.frac (846573590279972654709) 1000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he213 he231).trans he242
      have he244 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he245 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he246 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he247 : ((-137256332581 : Int) * 137438953472 - (-81322025047 : Int) * 274877906944) * 274877906944 = (25387717513 : Int) * 274877906944 * 137438953472 := by decide +kernel
      have he248 : N3.frac (-137256332581) 274877906944 - N3.frac (-81322025047) 137438953472 = N3.frac (25387717513) 274877906944 := N3.sub he244 he245 he246 he247
      have he249 : (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)).lo = N3.frac (25387717513) 274877906944 := (congrArg₂ (fun x y : Rat => x - y) he162 he165).trans he248
      have he250 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he252 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he253 : ((-34314083145 : Int) * 1099511627776 - (-650576200379 : Int) * 68719476736) * 1099511627776 = (101550870059 : Int) * 68719476736 * 1099511627776 := by decide +kernel
      have he254 : N3.frac (-34314083145) 68719476736 - N3.frac (-650576200379) 1099511627776 = N3.frac (101550870059) 1099511627776 := N3.sub he250 he251 he252 he253
      have he255 : (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)).hi = N3.frac (101550870059) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he163 he164).trans he254
      have he256 : (0 : Int) < 93750000000 := by decide +kernel
      have he257 : (0 : Int) < 1 := by decide +kernel
      have he258 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
      have he259 : (0 : Rat) ≤ q11RhoPQ 0 := by rw [he19] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he257 he256 he258)
      have he260 : (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g))).lo = (q11RhoPQ 0) * ((QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)).lo) := by simp only [QI.smul, if_pos he259]
      have he261 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he262 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he263 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he264 : (7 : Int) * (25387717513) * 25769803776000000000000 = (177714022591 : Int) * 93750000000 * (274877906944) := by decide +kernel
      have he265 : N3.frac (7) 93750000000 * N3.frac (25387717513) 274877906944 = N3.frac (177714022591) 25769803776000000000000 := N3.mul he261 he262 he263 he264
      have he266 : (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g))).lo = N3.frac (177714022591) 25769803776000000000000 := he260.trans ((congrArg₂ (fun x y : Rat => x * y) he19 he249).trans he265)
      have he267 : (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g))).hi = (q11RhoPQ 0) * ((QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)).hi) := by simp only [QI.smul, if_pos he259]
      have he268 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he269 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he270 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he271 : (7 : Int) * (101550870059) * 103079215104000000000000 = (710856090413 : Int) * 93750000000 * (1099511627776) := by decide +kernel
      have he272 : N3.frac (7) 93750000000 * N3.frac (101550870059) 1099511627776 = N3.frac (710856090413) 103079215104000000000000 := N3.mul he268 he269 he270 he271
      have he273 : (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g))).hi = N3.frac (710856090413) 103079215104000000000000 := he267.trans ((congrArg₂ (fun x y : Rat => x * y) he19 he255).trans he272)
      have he274 : (1 : Int) ≠ 0 := by decide +kernel
      have he275 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he276 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he277 : ((0 : Int) * 25769803776000000000000 + (177714022591 : Int) * 1) * 25769803776000000000000 = (177714022591 : Int) * 1 * 25769803776000000000000 := by decide +kernel
      have he278 : N3.frac (0) 1 + N3.frac (177714022591) 25769803776000000000000 = N3.frac (177714022591) 25769803776000000000000 := N3.add he274 he275 he276 he277
      have he279 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))).lo = N3.frac (177714022591) 25769803776000000000000 := (congrArg₂ (fun x y : Rat => x + y) he2 he266).trans he278
      have he280 : (1 : Int) ≠ 0 := by decide +kernel
      have he281 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he282 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he283 : ((0 : Int) * 103079215104000000000000 + (710856090413 : Int) * 1) * 103079215104000000000000 = (710856090413 : Int) * 1 * 103079215104000000000000 := by decide +kernel
      have he284 : N3.frac (0) 1 + N3.frac (710856090413) 103079215104000000000000 = N3.frac (710856090413) 103079215104000000000000 := N3.add he280 he281 he282 he283
      have he285 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))).hi = N3.frac (710856090413) 103079215104000000000000 := (congrArg₂ (fun x y : Rat => x + y) he3 he273).trans he284
      have he286 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he288 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he289 : ((-650576200379 : Int) * 1099511627776 - (-743664568047 : Int) * 1099511627776) * 274877906944 = (23272091917 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he290 : N3.frac (-650576200379) 1099511627776 - N3.frac (-743664568047) 1099511627776 = N3.frac (23272091917) 274877906944 := N3.sub he286 he287 he288 he289
      have he291 : (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)).lo = N3.frac (23272091917) 274877906944 := (congrArg₂ (fun x y : Rat => x - y) he164 he167).trans he290
      have he292 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he293 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he294 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he295 : ((-81322025047 : Int) * 549755813888 - (-371832284025 : Int) * 137438953472) * 549755813888 = (46544183837 : Int) * 137438953472 * 549755813888 := by decide +kernel
      have he296 : N3.frac (-81322025047) 137438953472 - N3.frac (-371832284025) 549755813888 = N3.frac (46544183837) 549755813888 := N3.sub he292 he293 he294 he295
      have he297 : (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)).hi = N3.frac (46544183837) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he165 he166).trans he296
      have he298 : (0 : Int) < 1 := by decide +kernel
      have he299 : (0 : Int) < 1 := by decide +kernel
      have he300 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he301 : (0 : Rat) ≤ q11RhoPQ 1 := by rw [he32] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he299 he298 he300)
      have he302 : (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g))).lo = (q11RhoPQ 1) * ((QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)).lo) := by simp only [QI.smul, if_pos he301]
      have he303 : (1 : Int) ≠ 0 := by decide +kernel
      have he304 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he305 : (1 : Int) ≠ 0 := by decide +kernel
      have he306 : (0 : Int) * (23272091917) * 1 = (0 : Int) * 1 * (274877906944) := by decide +kernel
      have he307 : N3.frac (0) 1 * N3.frac (23272091917) 274877906944 = N3.frac (0) 1 := N3.mul he303 he304 he305 he306
      have he308 : (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g))).lo = N3.frac (0) 1 := he302.trans ((congrArg₂ (fun x y : Rat => x * y) he32 he291).trans he307)
      have he309 : (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g))).hi = (q11RhoPQ 1) * ((QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)).hi) := by simp only [QI.smul, if_pos he301]
      have he310 : (1 : Int) ≠ 0 := by decide +kernel
      have he311 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he312 : (1 : Int) ≠ 0 := by decide +kernel
      have he313 : (0 : Int) * (46544183837) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he314 : N3.frac (0) 1 * N3.frac (46544183837) 549755813888 = N3.frac (0) 1 := N3.mul he310 he311 he312 he313
      have he315 : (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g))).hi = N3.frac (0) 1 := he309.trans ((congrArg₂ (fun x y : Rat => x * y) he32 he297).trans he314)
      have he316 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he317 : (1 : Int) ≠ 0 := by decide +kernel
      have he318 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he319 : ((177714022591 : Int) * 1 + (0 : Int) * 25769803776000000000000) * 25769803776000000000000 = (177714022591 : Int) * 25769803776000000000000 * 1 := by decide +kernel
      have he320 : N3.frac (177714022591) 25769803776000000000000 + N3.frac (0) 1 = N3.frac (177714022591) 25769803776000000000000 := N3.add he316 he317 he318 he319
      have he321 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))).lo = N3.frac (177714022591) 25769803776000000000000 := (congrArg₂ (fun x y : Rat => x + y) he279 he308).trans he320
      have he322 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he323 : (1 : Int) ≠ 0 := by decide +kernel
      have he324 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he325 : ((710856090413 : Int) * 1 + (0 : Int) * 103079215104000000000000) * 103079215104000000000000 = (710856090413 : Int) * 103079215104000000000000 * 1 := by decide +kernel
      have he326 : N3.frac (710856090413) 103079215104000000000000 + N3.frac (0) 1 = N3.frac (710856090413) 103079215104000000000000 := N3.add he322 he323 he324 he325
      have he327 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))).hi = N3.frac (710856090413) 103079215104000000000000 := (congrArg₂ (fun x y : Rat => x + y) he285 he315).trans he326
      have he328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he330 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he331 : ((-371832284025 : Int) * 1099511627776 - (-827734786075 : Int) * 549755813888) * 1099511627776 = (84070218025 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have he332 : N3.frac (-371832284025) 549755813888 - N3.frac (-827734786075) 1099511627776 = N3.frac (84070218025) 1099511627776 := N3.sub he328 he329 he330 he331
      have he333 : (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)).lo = N3.frac (84070218025) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he166 he169).trans he332
      have he334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he335 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he336 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he337 : ((-743664568047 : Int) * 1099511627776 - (-827734786081 : Int) * 1099511627776) * 549755813888 = (42035109017 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he338 : N3.frac (-743664568047) 1099511627776 - N3.frac (-827734786081) 1099511627776 = N3.frac (42035109017) 549755813888 := N3.sub he334 he335 he336 he337
      have he339 : (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)).hi = N3.frac (42035109017) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he167 he168).trans he338
      have he340 : (0 : Int) < 15000000000 := by decide +kernel
      have he341 : (0 : Int) < 1 := by decide +kernel
      have he342 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
      have he343 : (0 : Rat) ≤ q11RhoPQ 2 := by rw [he45] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he341 he340 he342)
      have he344 : (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g))).lo = (q11RhoPQ 2) * ((QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)).lo) := by simp only [QI.smul, if_pos he343]
      have he345 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he346 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he347 : (659706976665600000000 : Int) ≠ 0 := by decide +kernel
      have he348 : (4308106253 : Int) * (84070218025) * 659706976665600000000 = (14487337278583032413 : Int) * 15000000000 * (1099511627776) := by decide +kernel
      have he349 : N3.frac (4308106253) 15000000000 * N3.frac (84070218025) 1099511627776 = N3.frac (14487337278583032413) 659706976665600000000 := N3.mul he345 he346 he347 he348
      have he350 : (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g))).lo = N3.frac (14487337278583032413) 659706976665600000000 := he344.trans ((congrArg₂ (fun x y : Rat => x * y) he45 he333).trans he349)
      have he351 : (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g))).hi = (q11RhoPQ 2) * ((QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)).hi) := by simp only [QI.smul, if_pos he343]
      have he352 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he353 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he354 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have he355 : (4308106253 : Int) * (42035109017) * 8246337208320000000000 = (181091716001674383301 : Int) * 15000000000 * (549755813888) := by decide +kernel
      have he356 : N3.frac (4308106253) 15000000000 * N3.frac (42035109017) 549755813888 = N3.frac (181091716001674383301) 8246337208320000000000 := N3.mul he352 he353 he354 he355
      have he357 : (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g))).hi = N3.frac (181091716001674383301) 8246337208320000000000 := he351.trans ((congrArg₂ (fun x y : Rat => x * y) he45 he339).trans he356)
      have he358 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he359 : (659706976665600000000 : Int) ≠ 0 := by decide +kernel
      have he360 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he361 : ((177714022591 : Int) * 659706976665600000000 + (14487337278583032413 : Int) * 25769803776000000000000) * 137438953472000000000000 = (3018195267319273206527 : Int) * 25769803776000000000000 * 659706976665600000000 := by decide +kernel
      have he362 : N3.frac (177714022591) 25769803776000000000000 + N3.frac (14487337278583032413) 659706976665600000000 = N3.frac (3018195267319273206527) 137438953472000000000000 := N3.add he358 he359 he360 he361
      have he363 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))).lo = N3.frac (3018195267319273206527) 137438953472000000000000 := (congrArg₂ (fun x y : Rat => x + y) he321 he350).trans he362
      have he364 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he365 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have he366 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have he367 : ((710856090413 : Int) * 8246337208320000000000 + (181091716001674383301 : Int) * 103079215104000000000000) * 206158430208000000000000 = (4527292901463571763351 : Int) * 103079215104000000000000 * 8246337208320000000000 := by decide +kernel
      have he368 : N3.frac (710856090413) 103079215104000000000000 + N3.frac (181091716001674383301) 8246337208320000000000 = N3.frac (4527292901463571763351) 206158430208000000000000 := N3.add he364 he365 he366 he367
      have he369 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))).hi = N3.frac (4527292901463571763351) 206158430208000000000000 := (congrArg₂ (fun x y : Rat => x + y) he327 he357).trans he368
      have he370 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he371 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he372 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he373 : ((-827734786081 : Int) * 274877906944 - (-225538261739 : Int) * 1099511627776) * 1099511627776 = (74418260875 : Int) * 1099511627776 * 274877906944 := by decide +kernel
      have he374 : N3.frac (-827734786081) 1099511627776 - N3.frac (-225538261739) 274877906944 = N3.frac (74418260875) 1099511627776 := N3.sub he370 he371 he372 he373
      have he375 : (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)).lo = N3.frac (74418260875) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he168 he171).trans he374
      have he376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he377 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he378 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he379 : ((-827734786075 : Int) * 274877906944 - (-225538262047 : Int) * 1099511627776) * 1099511627776 = (74418262113 : Int) * 1099511627776 * 274877906944 := by decide +kernel
      have he380 : N3.frac (-827734786075) 1099511627776 - N3.frac (-225538262047) 274877906944 = N3.frac (74418262113) 1099511627776 := N3.sub he376 he377 he378 he379
      have he381 : (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)).hi = N3.frac (74418262113) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he169 he170).trans he380
      have he382 : (0 : Int) < 375000000000 := by decide +kernel
      have he383 : (0 : Int) < 1 := by decide +kernel
      have he384 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
      have he385 : (0 : Rat) ≤ q11RhoPQ 3 := by rw [he54] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he383 he382 he384)
      have he386 : (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g))).lo = (q11RhoPQ 3) * ((QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)).lo) := by simp only [QI.smul, if_pos he385]
      have he387 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he388 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he389 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have he390 : (206939134529 : Int) * (74418260875) * 3298534883328000000000 = (123200403989006738023 : Int) * 375000000000 * (1099511627776) := by decide +kernel
      have he391 : N3.frac (206939134529) 375000000000 * N3.frac (74418260875) 1099511627776 = N3.frac (123200403989006738023) 3298534883328000000000 := N3.mul he387 he388 he389 he390
      have he392 : (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g))).lo = N3.frac (123200403989006738023) 3298534883328000000000 := he386.trans ((congrArg₂ (fun x y : Rat => x * y) he54 he375).trans he391)
      have he393 : (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g))).hi = (q11RhoPQ 3) * ((QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)).hi) := by simp only [QI.smul, if_pos he385]
      have he394 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he396 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he397 : (206939134529 : Int) * (74418262113) * 137438953472000000000000 = (5133350251605496933259 : Int) * 375000000000 * (1099511627776) := by decide +kernel
      have he398 : N3.frac (206939134529) 375000000000 * N3.frac (74418262113) 1099511627776 = N3.frac (5133350251605496933259) 137438953472000000000000 := N3.mul he394 he395 he396 he397
      have he399 : (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g))).hi = N3.frac (5133350251605496933259) 137438953472000000000000 := he393.trans ((congrArg₂ (fun x y : Rat => x * y) he54 he381).trans he398)
      have he400 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he401 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have he402 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he403 : ((3018195267319273206527 : Int) * 3298534883328000000000 + (123200403989006738023 : Int) * 137438953472000000000000) * 51539607552000000000000 = (3056829537572957734057 : Int) * 137438953472000000000000 * 3298534883328000000000 := by decide +kernel
      have he404 : N3.frac (3018195267319273206527) 137438953472000000000000 + N3.frac (123200403989006738023) 3298534883328000000000 = N3.frac (3056829537572957734057) 51539607552000000000000 := N3.add he400 he401 he402 he403
      have he405 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))).lo = N3.frac (3056829537572957734057) 51539607552000000000000 := (congrArg₂ (fun x y : Rat => x + y) he363 he392).trans he404
      have he406 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have he407 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have he408 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he409 : ((4527292901463571763351 : Int) * 137438953472000000000000 + (5133350251605496933259 : Int) * 206158430208000000000000) * 412316860416000000000000 = (24454636557743634326479 : Int) * 206158430208000000000000 * 137438953472000000000000 := by decide +kernel
      have he410 : N3.frac (4527292901463571763351) 206158430208000000000000 + N3.frac (5133350251605496933259) 137438953472000000000000 = N3.frac (24454636557743634326479) 412316860416000000000000 := N3.add he406 he407 he408 he409
      have he411 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))).hi = N3.frac (24454636557743634326479) 412316860416000000000000 := (congrArg₂ (fun x y : Rat => x + y) he369 he399).trans he410
      have he412 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he413 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he414 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he415 : ((-225538262047 : Int) * 274877906944 - (-241547407577 : Int) * 274877906944) * 137438953472 = (8004572765 : Int) * 274877906944 * 274877906944 := by decide +kernel
      have he416 : N3.frac (-225538262047) 274877906944 - N3.frac (-241547407577) 274877906944 = N3.frac (8004572765) 137438953472 := N3.sub he412 he413 he414 he415
      have he417 : (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)).lo = N3.frac (8004572765) 137438953472 := (congrArg₂ (fun x y : Rat => x - y) he170 he173).trans he416
      have he418 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he419 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he420 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he421 : ((-225538261739 : Int) * 1099511627776 - (-966189630311 : Int) * 274877906944) * 1099511627776 = (64036583355 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have he422 : N3.frac (-225538261739) 274877906944 - N3.frac (-966189630311) 1099511627776 = N3.frac (64036583355) 1099511627776 := N3.sub he418 he419 he420 he421
      have he423 : (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)).hi = N3.frac (64036583355) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he171 he172).trans he422
      have he424 : (0 : Int) < 7500000000 := by decide +kernel
      have he425 : (0 : Int) < 1 := by decide +kernel
      have he426 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
      have he427 : (0 : Rat) ≤ q11RhoPQ 4 := by rw [he67] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he425 he424 he426)
      have he428 : (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g))).lo = (q11RhoPQ 4) * ((QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)).lo) := by simp only [QI.smul, if_pos he427]
      have he429 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he430 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he431 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have he432 : (5217083837 : Int) * (8004572765) * 206158430208000000000 = (8352105438874379861 : Int) * 7500000000 * (137438953472) := by decide +kernel
      have he433 : N3.frac (5217083837) 7500000000 * N3.frac (8004572765) 137438953472 = N3.frac (8352105438874379861) 206158430208000000000 := N3.mul he429 he430 he431 he432
      have he434 : (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g))).lo = N3.frac (8352105438874379861) 206158430208000000000 := he428.trans ((congrArg₂ (fun x y : Rat => x * y) he67 he417).trans he433)
      have he435 : (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g))).hi = (q11RhoPQ 4) * ((QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)).hi) := by simp only [QI.smul, if_pos he427]
      have he436 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he437 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he438 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have he439 : (5217083837 : Int) * (64036583355) * 549755813888000000000 = (22272281599871582209 : Int) * 7500000000 * (1099511627776) := by decide +kernel
      have he440 : N3.frac (5217083837) 7500000000 * N3.frac (64036583355) 1099511627776 = N3.frac (22272281599871582209) 549755813888000000000 := N3.mul he436 he437 he438 he439
      have he441 : (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g))).hi = N3.frac (22272281599871582209) 549755813888000000000 := he435.trans ((congrArg₂ (fun x y : Rat => x * y) he67 he423).trans he440)
      have he442 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he443 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have he444 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have he445 : ((3056829537572957734057 : Int) * 206158430208000000000 + (8352105438874379861 : Int) * 51539607552000000000000) * 17179869184000000000000 = (1714951965763850899769 : Int) * 51539607552000000000000 * 206158430208000000000 := by decide +kernel
      have he446 : N3.frac (3056829537572957734057) 51539607552000000000000 + N3.frac (8352105438874379861) 206158430208000000000 = N3.frac (1714951965763850899769) 17179869184000000000000 := N3.add he442 he443 he444 he445
      have he447 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))).lo = N3.frac (1714951965763850899769) 17179869184000000000000 := (congrArg₂ (fun x y : Rat => x + y) he405 he434).trans he446
      have he448 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he449 : (549755813888000000000 : Int) ≠ 0 := by decide +kernel
      have he450 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he451 : ((24454636557743634326479 : Int) * 549755813888000000000 + (22272281599871582209 : Int) * 412316860416000000000000) * 412316860416000000000000 = (41158847757647320983229 : Int) * 412316860416000000000000 * 549755813888000000000 := by decide +kernel
      have he452 : N3.frac (24454636557743634326479) 412316860416000000000000 + N3.frac (22272281599871582209) 549755813888000000000 = N3.frac (41158847757647320983229) 412316860416000000000000 := N3.add he448 he449 he450 he451
      have he453 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))).hi = N3.frac (41158847757647320983229) 412316860416000000000000 := (congrArg₂ (fun x y : Rat => x + y) he411 he441).trans he452
      have he454 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he455 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he456 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he457 : ((-966189630311 : Int) * 274877906944 - (-254748828739 : Int) * 1099511627776) * 1099511627776 = (52805684645 : Int) * 1099511627776 * 274877906944 := by decide +kernel
      have he458 : N3.frac (-966189630311) 1099511627776 - N3.frac (-254748828739) 274877906944 = N3.frac (52805684645) 1099511627776 := N3.sub he454 he455 he456 he457
      have he459 : (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)).lo = N3.frac (52805684645) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he172 he175).trans he458
      have he460 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he461 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he462 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he463 : ((-241547407577 : Int) * 549755813888 - (-509497657479 : Int) * 274877906944) * 549755813888 = (26402842325 : Int) * 274877906944 * 549755813888 := by decide +kernel
      have he464 : N3.frac (-241547407577) 274877906944 - N3.frac (-509497657479) 549755813888 = N3.frac (26402842325) 549755813888 := N3.sub he460 he461 he462 he463
      have he465 : (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)).hi = N3.frac (26402842325) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he173 he174).trans he464
      have he466 : (0 : Int) < 93750000000 := by decide +kernel
      have he467 : (0 : Int) < 1 := by decide +kernel
      have he468 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
      have he469 : (0 : Rat) ≤ q11RhoPQ 5 := by rw [he80] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he467 he466 he468)
      have he470 : (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g))).lo = (q11RhoPQ 5) * ((QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)).lo) := by simp only [QI.smul, if_pos he469]
      have he471 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he472 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he473 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have he474 : (80414701531 : Int) * (52805684645) * 20615843020800000000000 = (849270673973556938299 : Int) * 93750000000 * (1099511627776) := by decide +kernel
      have he475 : N3.frac (80414701531) 93750000000 * N3.frac (52805684645) 1099511627776 = N3.frac (849270673973556938299) 20615843020800000000000 := N3.mul he471 he472 he473 he474
      have he476 : (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g))).lo = N3.frac (849270673973556938299) 20615843020800000000000 := he470.trans ((congrArg₂ (fun x y : Rat => x * y) he80 he459).trans he475)
      have he477 : (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g))).hi = (q11RhoPQ 5) * ((QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)).hi) := by simp only [QI.smul, if_pos he469]
      have he478 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he479 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he480 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have he481 : (80414701531 : Int) * (26402842325) * 2061584302080000000000 = (84927067405397163983 : Int) * 93750000000 * (549755813888) := by decide +kernel
      have he482 : N3.frac (80414701531) 93750000000 * N3.frac (26402842325) 549755813888 = N3.frac (84927067405397163983) 2061584302080000000000 := N3.mul he478 he479 he480 he481
      have he483 : (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g))).hi = N3.frac (84927067405397163983) 2061584302080000000000 := he477.trans ((congrArg₂ (fun x y : Rat => x * y) he80 he465).trans he482)
      have he484 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have he485 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have he486 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he487 : ((1714951965763850899769 : Int) * 20615843020800000000000 + (849270673973556938299 : Int) * 17179869184000000000000) * 103079215104000000000000 = (14536065164450890090109 : Int) * 17179869184000000000000 * 20615843020800000000000 := by decide +kernel
      have he488 : N3.frac (1714951965763850899769) 17179869184000000000000 + N3.frac (849270673973556938299) 20615843020800000000000 = N3.frac (14536065164450890090109) 103079215104000000000000 := N3.add he484 he485 he486 he487
      have he489 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))).lo = N3.frac (14536065164450890090109) 103079215104000000000000 := (congrArg₂ (fun x y : Rat => x + y) he447 he476).trans he488
      have he490 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he491 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have he492 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he493 : ((41158847757647320983229 : Int) * 2061584302080000000000 + (84927067405397163983 : Int) * 412316860416000000000000) * 412316860416000000000000 = (58144261238726753779829 : Int) * 412316860416000000000000 * 2061584302080000000000 := by decide +kernel
      have he494 : N3.frac (41158847757647320983229) 412316860416000000000000 + N3.frac (84927067405397163983) 2061584302080000000000 = N3.frac (58144261238726753779829) 412316860416000000000000 := N3.add he490 he491 he492 he493
      have he495 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))).hi = N3.frac (58144261238726753779829) 412316860416000000000000 := (congrArg₂ (fun x y : Rat => x + y) he453 he483).trans he494
      have he496 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he497 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he498 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he499 : ((-509497657479 : Int) * 274877906944 - (-264892343219 : Int) * 549755813888) * 549755813888 = (20287028959 : Int) * 549755813888 * 274877906944 := by decide +kernel
      have he500 : N3.frac (-509497657479) 549755813888 - N3.frac (-264892343219) 274877906944 = N3.frac (20287028959) 549755813888 := N3.sub he496 he497 he498 he499
      have he501 : (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)).lo = N3.frac (20287028959) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he174 he177).trans he500
      have he502 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he503 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he504 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he505 : ((-254748828739 : Int) * 549755813888 - (-529784686439 : Int) * 274877906944) * 549755813888 = (20287028961 : Int) * 274877906944 * 549755813888 := by decide +kernel
      have he506 : N3.frac (-254748828739) 274877906944 - N3.frac (-529784686439) 549755813888 = N3.frac (20287028961) 549755813888 := N3.sub he502 he503 he504 he505
      have he507 : (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)).hi = N3.frac (20287028961) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he175 he176).trans he506
      have he508 : (0 : Int) < 93750000000 := by decide +kernel
      have he509 : (0 : Int) < 1 := by decide +kernel
      have he510 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
      have he511 : (0 : Rat) ≤ q11RhoPQ 6 := by rw [he93] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he509 he508 he510)
      have he512 : (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g))).lo = (q11RhoPQ 6) * ((QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)).lo) := by simp only [QI.smul, if_pos he511]
      have he513 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he514 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he515 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he516 : (93749999999 : Int) * (20287028959) * 51539607552000000000000 = (1901908964885962971041 : Int) * 93750000000 * (549755813888) := by decide +kernel
      have he517 : N3.frac (93749999999) 93750000000 * N3.frac (20287028959) 549755813888 = N3.frac (1901908964885962971041) 51539607552000000000000 := N3.mul he513 he514 he515 he516
      have he518 : (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g))).lo = N3.frac (1901908964885962971041) 51539607552000000000000 := he512.trans ((congrArg₂ (fun x y : Rat => x * y) he93 he501).trans he517)
      have he519 : (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g))).hi = (q11RhoPQ 6) * ((QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)).hi) := by simp only [QI.smul, if_pos he511]
      have he520 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he521 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he522 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have he523 : (93749999999 : Int) * (20287028961) * 17179869184000000000000 = (633969655024487657013 : Int) * 93750000000 * (549755813888) := by decide +kernel
      have he524 : N3.frac (93749999999) 93750000000 * N3.frac (20287028961) 549755813888 = N3.frac (633969655024487657013) 17179869184000000000000 := N3.mul he520 he521 he522 he523
      have he525 : (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g))).hi = N3.frac (633969655024487657013) 17179869184000000000000 := he519.trans ((congrArg₂ (fun x y : Rat => x * y) he93 he507).trans he524)
      have he526 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he527 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he528 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have he529 : ((14536065164450890090109 : Int) * 51539607552000000000000 + (1901908964885962971041 : Int) * 103079215104000000000000) * 34359738368000000000000 = (6113294364740938677397 : Int) * 103079215104000000000000 * 51539607552000000000000 := by decide +kernel
      have he530 : N3.frac (14536065164450890090109) 103079215104000000000000 + N3.frac (1901908964885962971041) 51539607552000000000000 = N3.frac (6113294364740938677397) 34359738368000000000000 := N3.add he526 he527 he528 he529
      have he531 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))).lo = N3.frac (6113294364740938677397) 34359738368000000000000 := (congrArg₂ (fun x y : Rat => x + y) he489 he518).trans he530
      have he532 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he533 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have he534 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he535 : ((58144261238726753779829 : Int) * 17179869184000000000000 + (633969655024487657013 : Int) * 412316860416000000000000) * 412316860416000000000000 = (73359532959314457548141 : Int) * 412316860416000000000000 * 17179869184000000000000 := by decide +kernel
      have he536 : N3.frac (58144261238726753779829) 412316860416000000000000 + N3.frac (633969655024487657013) 17179869184000000000000 = N3.frac (73359532959314457548141) 412316860416000000000000 := N3.add he532 he533 he534 he535
      have he537 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))).hi = N3.frac (73359532959314457548141) 412316860416000000000000 := (congrArg₂ (fun x y : Rat => x + y) he495 he525).trans he536
      have he538 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he540 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he541 : ((-529784686439 : Int) * 1099511627776 - (-1086714976119 : Int) * 549755813888) * 1099511627776 = (27145603241 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have he542 : N3.frac (-529784686439) 549755813888 - N3.frac (-1086714976119) 1099511627776 = N3.frac (27145603241) 1099511627776 := N3.sub he538 he539 he540 he541
      have he543 : (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)).lo = N3.frac (27145603241) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he176 he179).trans he542
      have he544 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he545 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he546 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he547 : ((-264892343219 : Int) * 1099511627776 - (-1086714978099 : Int) * 274877906944) * 1099511627776 = (27145605223 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have he548 : N3.frac (-264892343219) 274877906944 - N3.frac (-1086714978099) 1099511627776 = N3.frac (27145605223) 1099511627776 := N3.sub he544 he545 he546 he547
      have he549 : (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)).hi = N3.frac (27145605223) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he177 he178).trans he548
      have he550 : (0 : Int) < 93750000000 := by decide +kernel
      have he551 : (0 : Int) < 1 := by decide +kernel
      have he552 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
      have he553 : (0 : Rat) ≤ q11RhoPQ 7 := by rw [he98] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he551 he550 he552)
      have he554 : (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g))).lo = (q11RhoPQ 7) * ((QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)).lo) := by simp only [QI.smul, if_pos he553]
      have he555 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he556 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he557 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he558 : (93749999999 : Int) * (27145603241) * 103079215104000000000000 = (2544900303816604396759 : Int) * 93750000000 * (1099511627776) := by decide +kernel
      have he559 : N3.frac (93749999999) 93750000000 * N3.frac (27145603241) 1099511627776 = N3.frac (2544900303816604396759) 103079215104000000000000 := N3.mul he555 he556 he557 he558
      have he560 : (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g))).lo = N3.frac (2544900303816604396759) 103079215104000000000000 := he554.trans ((congrArg₂ (fun x y : Rat => x * y) he98 he543).trans he559)
      have he561 : (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g))).hi = (q11RhoPQ 7) * ((QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)).hi) := by simp only [QI.smul, if_pos he553]
      have he562 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he563 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he564 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he565 : (93749999999 : Int) * (27145605223) * 103079215104000000000000 = (2544900489629104394777 : Int) * 93750000000 * (1099511627776) := by decide +kernel
      have he566 : N3.frac (93749999999) 93750000000 * N3.frac (27145605223) 1099511627776 = N3.frac (2544900489629104394777) 103079215104000000000000 := N3.mul he562 he563 he564 he565
      have he567 : (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g))).hi = N3.frac (2544900489629104394777) 103079215104000000000000 := he561.trans ((congrArg₂ (fun x y : Rat => x * y) he98 he549).trans he566)
      have he568 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have he569 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he570 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have he571 : ((6113294364740938677397 : Int) * 103079215104000000000000 + (2544900303816604396759 : Int) * 34359738368000000000000) * 2061584302080000000000 = (417695667960788408579 : Int) * 34359738368000000000000 * 103079215104000000000000 := by decide +kernel
      have he572 : N3.frac (6113294364740938677397) 34359738368000000000000 + N3.frac (2544900303816604396759) 103079215104000000000000 = N3.frac (417695667960788408579) 2061584302080000000000 := N3.add he568 he569 he570 he571
      have he573 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))).lo = N3.frac (417695667960788408579) 2061584302080000000000 := (congrArg₂ (fun x y : Rat => x + y) he531 he560).trans he572
      have he574 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he575 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he576 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he577 : ((73359532959314457548141 : Int) * 103079215104000000000000 + (2544900489629104394777 : Int) * 412316860416000000000000) * 412316860416000000000000 = (83539134917830875127249 : Int) * 412316860416000000000000 * 103079215104000000000000 := by decide +kernel
      have he578 : N3.frac (73359532959314457548141) 412316860416000000000000 + N3.frac (2544900489629104394777) 103079215104000000000000 = N3.frac (83539134917830875127249) 412316860416000000000000 := N3.add he574 he575 he576 he577
      have he579 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))).hi = N3.frac (83539134917830875127249) 412316860416000000000000 := (congrArg₂ (fun x y : Rat => x + y) he537 he567).trans he578
      have he580 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he581 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he582 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he583 : ((389371167533 : Int) * 274877906944 - (53458899347 : Int) * 274877906944) * 137438953472 = (167956134093 : Int) * 274877906944 * 274877906944 := by decide +kernel
      have he584 : N3.frac (389371167533) 274877906944 - N3.frac (53458899347) 274877906944 = N3.frac (167956134093) 137438953472 := N3.sub he580 he581 he582 he583
      have he585 : (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)).lo = N3.frac (167956134093) 137438953472 := (congrArg₂ (fun x y : Rat => x - y) he182 he181).trans he584
      have he586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he588 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he589 : ((1557484670137 : Int) * 1099511627776 - (213835597385 : Int) * 1099511627776) * 68719476736 = (83978067047 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he590 : N3.frac (1557484670137) 1099511627776 - N3.frac (213835597385) 1099511627776 = N3.frac (83978067047) 68719476736 := N3.sub he586 he587 he588 he589
      have he591 : (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)).hi = N3.frac (83978067047) 68719476736 := (congrArg₂ (fun x y : Rat => x - y) he183 he180).trans he590
      have he592 : (0 : Int) < 187500000000 := by decide +kernel
      have he593 : (0 : Int) < 1 := by decide +kernel
      have he594 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
      have he595 : (0 : Rat) ≤ q11RhoFQ 0 := by rw [he112] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he593 he592 he594)
      have he596 : (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g))).lo = (q11RhoFQ 0) * ((QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)).lo) := by simp only [QI.smul, if_pos he595]
      have he597 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he598 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he599 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have he600 : (145909140791 : Int) * (167956134093) * 8589934592000000000000 = (8168778405362537362521 : Int) * 187500000000 * (137438953472) := by decide +kernel
      have he601 : N3.frac (145909140791) 187500000000 * N3.frac (167956134093) 137438953472 = N3.frac (8168778405362537362521) 8589934592000000000000 := N3.mul he597 he598 he599 he600
      have he602 : (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g))).lo = N3.frac (8168778405362537362521) 8589934592000000000000 := he596.trans ((congrArg₂ (fun x y : Rat => x * y) he112 he585).trans he601)
      have he603 : (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g))).hi = (q11RhoFQ 0) * ((QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)).hi) := by simp only [QI.smul, if_pos he595]
      have he604 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he605 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he606 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have he607 : (145909140791 : Int) * (83978067047) * 12884901888000000000000 = (12253167608116760614177 : Int) * 187500000000 * (68719476736) := by decide +kernel
      have he608 : N3.frac (145909140791) 187500000000 * N3.frac (83978067047) 68719476736 = N3.frac (12253167608116760614177) 12884901888000000000000 := N3.mul he604 he605 he606 he607
      have he609 : (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g))).hi = N3.frac (12253167608116760614177) 12884901888000000000000 := he603.trans ((congrArg₂ (fun x y : Rat => x * y) he112 he591).trans he608)
      have he610 : (1 : Int) ≠ 0 := by decide +kernel
      have he611 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have he612 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have he613 : ((0 : Int) * 8589934592000000000000 + (8168778405362537362521 : Int) * 1) * 8589934592000000000000 = (8168778405362537362521 : Int) * 1 * 8589934592000000000000 := by decide +kernel
      have he614 : N3.frac (0) 1 + N3.frac (8168778405362537362521) 8589934592000000000000 = N3.frac (8168778405362537362521) 8589934592000000000000 := N3.add he610 he611 he612 he613
      have he615 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))).lo = N3.frac (8168778405362537362521) 8589934592000000000000 := (congrArg₂ (fun x y : Rat => x + y) he2 he602).trans he614
      have he616 : (1 : Int) ≠ 0 := by decide +kernel
      have he617 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have he618 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have he619 : ((0 : Int) * 12884901888000000000000 + (12253167608116760614177 : Int) * 1) * 12884901888000000000000 = (12253167608116760614177 : Int) * 1 * 12884901888000000000000 := by decide +kernel
      have he620 : N3.frac (0) 1 + N3.frac (12253167608116760614177) 12884901888000000000000 = N3.frac (12253167608116760614177) 12884901888000000000000 := N3.add he616 he617 he618 he619
      have he621 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))).hi = N3.frac (12253167608116760614177) 12884901888000000000000 := (congrArg₂ (fun x y : Rat => x + y) he3 he609).trans he620
      have he622 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he625 : ((398219442959 : Int) * 1099511627776 - (1557484670137 : Int) * 137438953472) * 1099511627776 = (1628270873535 : Int) * 137438953472 * 1099511627776 := by decide +kernel
      have he626 : N3.frac (398219442959) 137438953472 - N3.frac (1557484670137) 1099511627776 = N3.frac (1628270873535) 1099511627776 := N3.sub he622 he623 he624 he625
      have he627 : (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)).lo = N3.frac (1628270873535) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he184 he183).trans he626
      have he628 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he629 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he631 : ((1592877771889 : Int) * 274877906944 - (389371167533 : Int) * 549755813888) * 549755813888 = (814135436823 : Int) * 549755813888 * 274877906944 := by decide +kernel
      have he632 : N3.frac (1592877771889) 549755813888 - N3.frac (389371167533) 274877906944 = N3.frac (814135436823) 549755813888 := N3.sub he628 he629 he630 he631
      have he633 : (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)).hi = N3.frac (814135436823) 549755813888 := (congrArg₂ (fun x y : Rat => x - y) he185 he182).trans he632
      have he634 : (0 : Int) < 300000000000 := by decide +kernel
      have he635 : (0 : Int) < 1 := by decide +kernel
      have he636 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
      have he637 : (0 : Rat) ≤ q11RhoFQ 1 := by rw [he125] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he635 he634 he636)
      have he638 : (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g))).lo = (q11RhoFQ 1) * ((QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)).lo) := by simp only [QI.smul, if_pos he637]
      have he639 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he640 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he641 : (21990232555520000000000 : Int) ≠ 0 := by decide +kernel
      have he642 : (65207867581 : Int) * (1628270873535) * 21990232555520000000000 = (7078404767164631824589 : Int) * 300000000000 * (1099511627776) := by decide +kernel
      have he643 : N3.frac (65207867581) 300000000000 * N3.frac (1628270873535) 1099511627776 = N3.frac (7078404767164631824589) 21990232555520000000000 := N3.mul he639 he640 he641 he642
      have he644 : (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g))).lo = N3.frac (7078404767164631824589) 21990232555520000000000 := he638.trans ((congrArg₂ (fun x y : Rat => x * y) he125 he627).trans he643)
      have he645 : (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g))).hi = (q11RhoFQ 1) * ((QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)).hi) := by simp only [QI.smul, if_pos he637]
      have he646 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he647 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he648 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have he649 : (65207867581 : Int) * (814135436823) * 54975581388800000000000 = (17696011919117925111721 : Int) * 300000000000 * (549755813888) := by decide +kernel
      have he650 : N3.frac (65207867581) 300000000000 * N3.frac (814135436823) 549755813888 = N3.frac (17696011919117925111721) 54975581388800000000000 := N3.mul he646 he647 he648 he649
      have he651 : (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g))).hi = N3.frac (17696011919117925111721) 54975581388800000000000 := he645.trans ((congrArg₂ (fun x y : Rat => x * y) he125 he633).trans he650)
      have he652 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have he653 : (21990232555520000000000 : Int) ≠ 0 := by decide +kernel
      have he654 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he655 : ((8168778405362537362521 : Int) * 21990232555520000000000 + (7078404767164631824589 : Int) * 8589934592000000000000) * 549755813888000000000000 = (699761937122318186816069 : Int) * 8589934592000000000000 * 21990232555520000000000 := by decide +kernel
      have he656 : N3.frac (8168778405362537362521) 8589934592000000000000 + N3.frac (7078404767164631824589) 21990232555520000000000 = N3.frac (699761937122318186816069) 549755813888000000000000 := N3.add he652 he653 he654 he655
      have he657 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))).lo = N3.frac (699761937122318186816069) 549755813888000000000000 := (congrArg₂ (fun x y : Rat => x + y) he615 he644).trans he656
      have he658 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have he659 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have he660 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have he661 : ((12253167608116760614177 : Int) * 54975581388800000000000 + (17696011919117925111721 : Int) * 12884901888000000000000) * 824633720832000000000000 = (1049642905706241555983143 : Int) * 12884901888000000000000 * 54975581388800000000000 := by decide +kernel
      have he662 : N3.frac (12253167608116760614177) 12884901888000000000000 + N3.frac (17696011919117925111721) 54975581388800000000000 = N3.frac (1049642905706241555983143) 824633720832000000000000 := N3.add he658 he659 he660 he661
      have he663 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))).hi = N3.frac (1049642905706241555983143) 824633720832000000000000 := (congrArg₂ (fun x y : Rat => x + y) he621 he651).trans he662
      have he664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he665 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he666 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he667 : ((5039701744737 : Int) * 549755813888 - (1592877771889 : Int) * 1099511627776) * 1099511627776 = (1853946200959 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have he668 : N3.frac (5039701744737) 1099511627776 - N3.frac (1592877771889) 549755813888 = N3.frac (1853946200959) 1099511627776 := N3.sub he664 he665 he666 he667
      have he669 : (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)).lo = N3.frac (1853946200959) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he186 he185).trans he668
      have he670 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he671 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he672 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he673 : ((629962718093 : Int) * 137438953472 - (398219442959 : Int) * 137438953472) * 68719476736 = (115871637567 : Int) * 137438953472 * 137438953472 := by decide +kernel
      have he674 : N3.frac (629962718093) 137438953472 - N3.frac (398219442959) 137438953472 = N3.frac (115871637567) 68719476736 := N3.sub he670 he671 he672 he673
      have he675 : (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)).hi = N3.frac (115871637567) 68719476736 := (congrArg₂ (fun x y : Rat => x - y) he187 he184).trans he674
      have he676 : (0 : Int) < 500000000000 := by decide +kernel
      have he677 : (0 : Int) < 1 := by decide +kernel
      have he678 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
      have he679 : (0 : Rat) ≤ q11RhoFQ 2 := by rw [he138] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he677 he676 he678)
      have he680 : (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g))).lo = (q11RhoFQ 2) * ((QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)).lo) := by simp only [QI.smul, if_pos he679]
      have he681 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he682 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he683 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he684 : (2229178589 : Int) * (1853946200959) * 549755813888000000000000 = (4132777176335694066851 : Int) * 500000000000 * (1099511627776) := by decide +kernel
      have he685 : N3.frac (2229178589) 500000000000 * N3.frac (1853946200959) 1099511627776 = N3.frac (4132777176335694066851) 549755813888000000000000 := N3.mul he681 he682 he683 he684
      have he686 : (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g))).lo = N3.frac (4132777176335694066851) 549755813888000000000000 := he680.trans ((congrArg₂ (fun x y : Rat => x * y) he138 he669).trans he685)
      have he687 : (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g))).hi = (q11RhoFQ 2) * ((QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)).hi) := by simp only [QI.smul, if_pos he679]
      have he688 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he689 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he690 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have he691 : (2229178589 : Int) * (115871637567) * 34359738368000000000000 = (258298573536724452963 : Int) * 500000000000 * (68719476736) := by decide +kernel
      have he692 : N3.frac (2229178589) 500000000000 * N3.frac (115871637567) 68719476736 = N3.frac (258298573536724452963) 34359738368000000000000 := N3.mul he688 he689 he690 he691
      have he693 : (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g))).hi = N3.frac (258298573536724452963) 34359738368000000000000 := he687.trans ((congrArg₂ (fun x y : Rat => x * y) he138 he675).trans he692)
      have he694 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he695 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have he696 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have he697 : ((699761937122318186816069 : Int) * 549755813888000000000000 + (4132777176335694066851 : Int) * 549755813888000000000000) * 13743895347200000000000 = (17597367857466347022073 : Int) * 549755813888000000000000 * 549755813888000000000000 := by decide +kernel
      have he698 : N3.frac (699761937122318186816069) 549755813888000000000000 + N3.frac (4132777176335694066851) 549755813888000000000000 = N3.frac (17597367857466347022073) 13743895347200000000000 := N3.add he694 he695 he696 he697
      have he699 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))).lo = N3.frac (17597367857466347022073) 13743895347200000000000 := (congrArg₂ (fun x y : Rat => x + y) he657 he686).trans he698
      have he700 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have he701 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have he702 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have he703 : ((1049642905706241555983143 : Int) * 34359738368000000000000 + (258298573536724452963 : Int) * 824633720832000000000000) * 164926744166400000000000 = (211168414294224588570851 : Int) * 824633720832000000000000 * 34359738368000000000000 := by decide +kernel
      have he704 : N3.frac (1049642905706241555983143) 824633720832000000000000 + N3.frac (258298573536724452963) 34359738368000000000000 = N3.frac (211168414294224588570851) 164926744166400000000000 := N3.add he700 he701 he702 he703
      have he705 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))).hi = N3.frac (211168414294224588570851) 164926744166400000000000 := (congrArg₂ (fun x y : Rat => x + y) he663 he693).trans he704
      have he706 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he707 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he709 : ((7080703638679 : Int) * 137438953472 - (629962718093 : Int) * 1099511627776) * 1099511627776 = (2041001893935 : Int) * 1099511627776 * 137438953472 := by decide +kernel
      have he710 : N3.frac (7080703638679) 1099511627776 - N3.frac (629962718093) 137438953472 = N3.frac (2041001893935) 1099511627776 := N3.sub he706 he707 he708 he709
      have he711 : (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g)).lo = N3.frac (2041001893935) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he188 he187).trans he710
      have he712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he714 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he715 : ((7080703638901 : Int) * 1099511627776 - (5039701744737 : Int) * 1099511627776) * 274877906944 = (510250473541 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he716 : N3.frac (7080703638901) 1099511627776 - N3.frac (5039701744737) 1099511627776 = N3.frac (510250473541) 274877906944 := N3.sub he712 he713 he714 he715
      have he717 : (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g)).hi = N3.frac (510250473541) 274877906944 := (congrArg₂ (fun x y : Rat => x - y) he189 he186).trans he716
      have he718 : (0 : Int) < 1 := by decide +kernel
      have he719 : (0 : Int) < 1 := by decide +kernel
      have he720 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he721 : (0 : Rat) ≤ q11RhoFQ 3 := by rw [he150] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he719 he718 he720)
      have he722 : (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))).lo = (q11RhoFQ 3) * ((QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g)).lo) := by simp only [QI.smul, if_pos he721]
      have he723 : (1 : Int) ≠ 0 := by decide +kernel
      have he724 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he725 : (1 : Int) ≠ 0 := by decide +kernel
      have he726 : (0 : Int) * (2041001893935) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he727 : N3.frac (0) 1 * N3.frac (2041001893935) 1099511627776 = N3.frac (0) 1 := N3.mul he723 he724 he725 he726
      have he728 : (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))).lo = N3.frac (0) 1 := he722.trans ((congrArg₂ (fun x y : Rat => x * y) he150 he711).trans he727)
      have he729 : (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))).hi = (q11RhoFQ 3) * ((QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g)).hi) := by simp only [QI.smul, if_pos he721]
      have he730 : (1 : Int) ≠ 0 := by decide +kernel
      have he731 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he732 : (1 : Int) ≠ 0 := by decide +kernel
      have he733 : (0 : Int) * (510250473541) * 1 = (0 : Int) * 1 * (274877906944) := by decide +kernel
      have he734 : N3.frac (0) 1 * N3.frac (510250473541) 274877906944 = N3.frac (0) 1 := N3.mul he730 he731 he732 he733
      have he735 : (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))).hi = N3.frac (0) 1 := he729.trans ((congrArg₂ (fun x y : Rat => x * y) he150 he717).trans he734)
      have he736 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have he737 : (1 : Int) ≠ 0 := by decide +kernel
      have he738 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have he739 : ((17597367857466347022073 : Int) * 1 + (0 : Int) * 13743895347200000000000) * 13743895347200000000000 = (17597367857466347022073 : Int) * 13743895347200000000000 * 1 := by decide +kernel
      have he740 : N3.frac (17597367857466347022073) 13743895347200000000000 + N3.frac (0) 1 = N3.frac (17597367857466347022073) 13743895347200000000000 := N3.add he736 he737 he738 he739
      have he741 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g)))).lo = N3.frac (17597367857466347022073) 13743895347200000000000 := (congrArg₂ (fun x y : Rat => x + y) he699 he728).trans he740
      have he742 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have he743 : (1 : Int) ≠ 0 := by decide +kernel
      have he744 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have he745 : ((211168414294224588570851 : Int) * 1 + (0 : Int) * 164926744166400000000000) * 164926744166400000000000 = (211168414294224588570851 : Int) * 164926744166400000000000 * 1 := by decide +kernel
      have he746 : N3.frac (211168414294224588570851) 164926744166400000000000 + N3.frac (0) 1 = N3.frac (211168414294224588570851) 164926744166400000000000 := N3.add he742 he743 he744 he745
      have he747 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g)))).hi = N3.frac (211168414294224588570851) 164926744166400000000000 := (congrArg₂ (fun x y : Rat => x + y) he705 he735).trans he746
      have he748 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he749 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he751 : ((-137256332581 : Int) * 1099511627776 - (-1086714976119 : Int) * 274877906944) * 1099511627776 = (537689645795 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have he752 : N3.frac (-137256332581) 274877906944 - N3.frac (-1086714976119) 1099511627776 = N3.frac (537689645795) 1099511627776 := N3.sub he748 he749 he750 he751
      have he753 : (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)).lo = N3.frac (537689645795) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he162 he179).trans he752
      have he754 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he756 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he757 : ((-34314083145 : Int) * 1099511627776 - (-1086714978099 : Int) * 68719476736) * 1099511627776 = (537689647779 : Int) * 68719476736 * 1099511627776 := by decide +kernel
      have he758 : N3.frac (-34314083145) 68719476736 - N3.frac (-1086714978099) 1099511627776 = N3.frac (537689647779) 1099511627776 := N3.sub he754 he755 he756 he757
      have he759 : (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)).hi = N3.frac (537689647779) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he163 he178).trans he758
      have he760 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he761 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he762 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he763 : ((-322446633507 : Int) * 549755813888 - (-424592701215 : Int) * 1099511627776) * 1099511627776 = (526738768923 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have he764 : N3.frac (-322446633507) 1099511627776 - N3.frac (-424592701215) 549755813888 = N3.frac (526738768923) 1099511627776 := N3.sub he760 he761 he762 he763
      have he765 : (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g)).lo = N3.frac (526738768923) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he190 he193).trans he764
      have he766 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he767 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he768 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he769 : ((-322446633255 : Int) * 549755813888 - (-424592701219 : Int) * 1099511627776) * 1099511627776 = (526738769183 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have he770 : N3.frac (-322446633255) 1099511627776 - N3.frac (-424592701219) 549755813888 = N3.frac (526738769183) 1099511627776 := N3.sub he766 he767 he768 he769
      have he771 : (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g)).hi = N3.frac (526738769183) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he191 he192).trans he770
      have he772 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he773 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he774 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he775 : ((537689645795 : Int) * 1099511627776 + (526738768923 : Int) * 1099511627776) * 549755813888 = (532214207359 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he776 : N3.frac (537689645795) 1099511627776 + N3.frac (526738768923) 1099511627776 = N3.frac (532214207359) 549755813888 := N3.add he772 he773 he774 he775
      have he777 : (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))).lo = N3.frac (532214207359) 549755813888 := (congrArg₂ (fun x y : Rat => x + y) he753 he765).trans he776
      have he778 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he779 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he780 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he781 : ((537689647779 : Int) * 1099511627776 + (526738769183 : Int) * 1099511627776) * 549755813888 = (532214208481 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he782 : N3.frac (537689647779) 1099511627776 + N3.frac (526738769183) 1099511627776 = N3.frac (532214208481) 549755813888 := N3.add he778 he779 he780 he781
      have he783 : (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))).hi = N3.frac (532214208481) 549755813888 := (congrArg₂ (fun x y : Rat => x + y) he759 he771).trans he782
      have he784 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he785 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he786 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he787 : ((213835597385 : Int) * 1099511627776 - (-322446633255 : Int) * 1099511627776) * 68719476736 = (33517639415 : Int) * 1099511627776 * 1099511627776 := by decide +kernel
      have he788 : N3.frac (213835597385) 1099511627776 - N3.frac (-322446633255) 1099511627776 = N3.frac (33517639415) 68719476736 := N3.sub he784 he785 he786 he787
      have he789 : (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g)).lo = N3.frac (33517639415) 68719476736 := (congrArg₂ (fun x y : Rat => x - y) he180 he191).trans he788
      have he790 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he791 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he792 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he793 : ((53458899347 : Int) * 1099511627776 - (-322446633507 : Int) * 274877906944) * 1099511627776 = (536282230895 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have he794 : N3.frac (53458899347) 274877906944 - N3.frac (-322446633507) 1099511627776 = N3.frac (536282230895) 1099511627776 := N3.sub he790 he791 he792 he793
      have he795 : (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g)).hi = N3.frac (536282230895) 1099511627776 := (congrArg₂ (fun x y : Rat => x - y) he181 he190).trans he794
      have he796 : (10240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he797 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have he798 : (20480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he799 : ((59087822674679799635039910137 : Int) * 68719476736 + (33517639415 : Int) * 10240000000000000000000000000) * 20480000000000000000000000000 = (128164680304563132442687242149 : Int) * 10240000000000000000000000000 * 68719476736 := by decide +kernel
      have he800 : N3.frac (59087822674679799635039910137) 10240000000000000000000000000 + N3.frac (33517639415) 68719476736 = N3.frac (128164680304563132442687242149) 20480000000000000000000000000 := N3.add he796 he797 he798 he799
      have he801 : (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))).lo = N3.frac (128164680304563132442687242149) 20480000000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he204 he789).trans he800
      have he802 : (1280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he803 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he804 : (327680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he805 : ((7385977838181322286383801381 : Int) * 1099511627776 + (536282230895 : Int) * 1280000000000000000000000000) * 327680000000000000000000000000 = (2050634885933670958164594950411 : Int) * 1280000000000000000000000000 * 1099511627776 := by decide +kernel
      have he806 : N3.frac (7385977838181322286383801381) 1280000000000000000000000000 + N3.frac (536282230895) 1099511627776 = N3.frac (2050634885933670958164594950411) 327680000000000000000000000000 := N3.add he802 he803 he804 he805
      have he807 : (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))).hi = N3.frac (2050634885933670958164594950411) 327680000000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he211 he795).trans he806
      have he808 : (20480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he809 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he810 : (20480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he811 : ((128164680304563132442687242149 : Int) * 2000000000000000000000 + (1693147180559945309417 : Int) * 20480000000000000000000000000) * 20480000000000000000000000000 = (145502507433496972411117322149 : Int) * 20480000000000000000000000000 * 2000000000000000000000 := by decide +kernel
      have he812 : N3.frac (128164680304563132442687242149) 20480000000000000000000000000 + N3.frac (1693147180559945309417) 2000000000000000000000 = N3.frac (145502507433496972411117322149) 20480000000000000000000000000 := N3.add he808 he809 he810 he811
      have he813 : (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)))).lo = N3.frac (145502507433496972411117322149) 20480000000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he801 he237).trans he812
      have he814 : (327680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he815 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he816 : (327680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he817 : ((2050634885933670958164594950411 : Int) * 1000000000000000000000 + (846573590279972654709 : Int) * 327680000000000000000000000000) * 327680000000000000000000000000 = (2328040119996612397659640070411 : Int) * 327680000000000000000000000000 * 1000000000000000000000 := by decide +kernel
      have he818 : N3.frac (2050634885933670958164594950411) 327680000000000000000000000000 + N3.frac (846573590279972654709) 1000000000000000000000 = N3.frac (2328040119996612397659640070411) 327680000000000000000000000000 := N3.add he814 he815 he816 he817
      have he819 : (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2)))).hi = N3.frac (2328040119996612397659640070411) 327680000000000000000000000000 := (congrArg₂ (fun x y : Rat => x + y) he807 he243).trans he818
      have he820 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he821 : (327680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he822 : (327680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he823 : ((532214207359 : Int) * 327680000000000000000000000000 - (2328040119996612397659640070411 : Int) * 549755813888) * 327680000000000000000000000000 = (-2010815732256119576919893976661 : Int) * 549755813888 * 327680000000000000000000000000 := by decide +kernel
      have he824 : N3.frac (532214207359) 549755813888 - N3.frac (2328040119996612397659640070411) 327680000000000000000000000000 = N3.frac (-2010815732256119576919893976661) 327680000000000000000000000000 := N3.sub he820 he821 he822 he823
      have he825 : (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))).lo = N3.frac (-2010815732256119576919893976661) 327680000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he777 he819).trans he824
      have he826 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he827 : (20480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he828 : (163840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he829 : ((532214208481 : Int) * 20480000000000000000000000000 - (145502507433496972411117322149 : Int) * 549755813888) * 163840000000000000000000000000 = (-1005407865263347311729124124067 : Int) * 549755813888 * 20480000000000000000000000000 := by decide +kernel
      have he830 : N3.frac (532214208481) 549755813888 - N3.frac (145502507433496972411117322149) 20480000000000000000000000000 = N3.frac (-1005407865263347311729124124067) 163840000000000000000000000000 := N3.sub he826 he827 he828 he829
      have he831 : (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))).hi = N3.frac (-1005407865263347311729124124067) 163840000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he783 he813).trans he830
      have he832 : (0 : Int) < 1 := by decide +kernel
      have he833 : (0 : Int) < 1 := by decide +kernel
      have he834 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have he835 : (0 : Rat) ≤ (2 : Rat) := by rw [he5] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he833 he832 he834)
      have he836 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g))))).lo = ((2 : Rat)) * ((QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))).lo) := by simp only [QI.smul, if_pos he835]
      have he837 : (1 : Int) ≠ 0 := by decide +kernel
      have he838 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have he839 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have he840 : (2 : Int) * (417695667960788408579) * 1030792151040000000000 = (417695667960788408579 : Int) * 1 * (2061584302080000000000) := by decide +kernel
      have he841 : N3.frac (2) 1 * N3.frac (417695667960788408579) 2061584302080000000000 = N3.frac (417695667960788408579) 1030792151040000000000 := N3.mul he837 he838 he839 he840
      have he842 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g))))).lo = N3.frac (417695667960788408579) 1030792151040000000000 := he836.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he573).trans he841)
      have he843 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g))))).hi = ((2 : Rat)) * ((QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))).hi) := by simp only [QI.smul, if_pos he835]
      have he844 : (1 : Int) ≠ 0 := by decide +kernel
      have he845 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have he846 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have he847 : (2 : Int) * (83539134917830875127249) * 206158430208000000000000 = (83539134917830875127249 : Int) * 1 * (412316860416000000000000) := by decide +kernel
      have he848 : N3.frac (2) 1 * N3.frac (83539134917830875127249) 412316860416000000000000 = N3.frac (83539134917830875127249) 206158430208000000000000 := N3.mul he844 he845 he846 he847
      have he849 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g))))).hi = N3.frac (83539134917830875127249) 206158430208000000000000 := he843.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he579).trans he848)
      have he850 : (327680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he851 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have he852 : (251658240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he853 : ((-2010815732256119576919893976661 : Int) * 206158430208000000000000 - (83539134917830875127249 : Int) * 327680000000000000000000000000) * 251658240000000000000000000000000 = (-1646282965426692602563796201028773 : Int) * 327680000000000000000000000000 * 206158430208000000000000 := by decide +kernel
      have he854 : N3.frac (-2010815732256119576919893976661) 327680000000000000000000000000 - N3.frac (83539134917830875127249) 206158430208000000000000 = N3.frac (-1646282965426692602563796201028773) 251658240000000000000000000000000 := N3.sub he850 he851 he852 he853
      have he855 : (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))))).lo = N3.frac (-1646282965426692602563796201028773) 251658240000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he825 he849).trans he854
      have he856 : (163840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he857 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have he858 : (31457280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he859 : ((-1005407865263347311729124124067 : Int) * 1030792151040000000000 - (417695667960788408579 : Int) * 163840000000000000000000000000) * 31457280000000000000000000000000 = (-205785370310030103547395884555239 : Int) * 163840000000000000000000000000 * 1030792151040000000000 := by decide +kernel
      have he860 : N3.frac (-1005407865263347311729124124067) 163840000000000000000000000000 - N3.frac (417695667960788408579) 1030792151040000000000 = N3.frac (-205785370310030103547395884555239) 31457280000000000000000000000000 := N3.sub he856 he857 he858 he859
      have he861 : (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))))).hi = N3.frac (-205785370310030103547395884555239) 31457280000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he831 he842).trans he860
      have he862 : (251658240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he863 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have he864 : (1006632960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he865 : ((-1646282965426692602563796201028773 : Int) * 164926744166400000000000 - (211168414294224588570851 : Int) * 251658240000000000000000000000000) * 1006632960000000000000000000000000 = (-7874001577858043533856570302161967 : Int) * 251658240000000000000000000000000 * 164926744166400000000000 := by decide +kernel
      have he866 : N3.frac (-1646282965426692602563796201028773) 251658240000000000000000000000000 - N3.frac (211168414294224588570851) 164926744166400000000000 = N3.frac (-7874001577858043533856570302161967) 1006632960000000000000000000000000 := N3.sub he862 he863 he864 he865
      have he867 : (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))))).lo = N3.frac (-7874001577858043533856570302161967) 1006632960000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he855 he747).trans he866
      have he868 : (31457280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he869 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have he870 : (251658240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he871 : ((-205785370310030103547395884555239 : Int) * 13743895347200000000000 - (17597367857466347022073 : Int) * 31457280000000000000000000000000) * 251658240000000000000000000000000 = (-1968500391510996694261851402613787 : Int) * 31457280000000000000000000000000 * 13743895347200000000000 := by decide +kernel
      have he872 : N3.frac (-205785370310030103547395884555239) 31457280000000000000000000000000 - N3.frac (17597367857466347022073) 13743895347200000000000 = N3.frac (-1968500391510996694261851402613787) 251658240000000000000000000000000 := N3.sub he868 he869 he870 he871
      have he873 : (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))))).hi = N3.frac (-1968500391510996694261851402613787) 251658240000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he861 he741).trans he872
      have he874 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he875 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he876 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he877 : ((4462013570425458314171 : Int) * 1099511627776 - (704348654393 : Int) * 51539607552000000000000) * 51539607552000000000000 = (-28554329604246416685829 : Int) * 51539607552000000000000 * 1099511627776 := by decide +kernel
      have he878 : N3.frac (4462013570425458314171) 51539607552000000000000 - N3.frac (704348654393) 1099511627776 = N3.frac (-28554329604246416685829) 51539607552000000000000 := N3.sub he874 he875 he876 he877
      have he879 : (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v)).lo = N3.frac (-28554329604246416685829) 51539607552000000000000 := (congrArg₂ (fun x y : Rat => x - y) he155 he161).trans he878
      have he880 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he881 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he882 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he883 : ((8924027140935469454039 : Int) * 1099511627776 - (704348654341 : Int) * 103079215104000000000000) * 103079215104000000000000 = (-57108659203533280545961 : Int) * 103079215104000000000000 * 1099511627776 := by decide +kernel
      have he884 : N3.frac (8924027140935469454039) 103079215104000000000000 - N3.frac (704348654341) 1099511627776 = N3.frac (-57108659203533280545961) 103079215104000000000000 := N3.sub he880 he881 he882 he883
      have he885 : (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v)).hi = N3.frac (-57108659203533280545961) 103079215104000000000000 := (congrArg₂ (fun x y : Rat => x - y) he156 he160).trans he884
      have he886 : (0 : Int) < 1 := by decide +kernel
      have he887 : (0 : Int) < 1 := by decide +kernel
      have he888 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have he889 : (0 : Rat) ≤ (2 : Rat) := by rw [he5] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he887 he886 he888)
      have he890 : (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v))).lo = ((2 : Rat)) * ((QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v)).lo) := by simp only [QI.smul, if_pos he889]
      have he891 : (1 : Int) ≠ 0 := by decide +kernel
      have he892 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he893 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he894 : (2 : Int) * (-28554329604246416685829) * 25769803776000000000000 = (-28554329604246416685829 : Int) * 1 * (51539607552000000000000) := by decide +kernel
      have he895 : N3.frac (2) 1 * N3.frac (-28554329604246416685829) 51539607552000000000000 = N3.frac (-28554329604246416685829) 25769803776000000000000 := N3.mul he891 he892 he893 he894
      have he896 : (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v))).lo = N3.frac (-28554329604246416685829) 25769803776000000000000 := he890.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he879).trans he895)
      have he897 : (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v))).hi = ((2 : Rat)) * ((QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v)).hi) := by simp only [QI.smul, if_pos he889]
      have he898 : (1 : Int) ≠ 0 := by decide +kernel
      have he899 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have he900 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he901 : (2 : Int) * (-57108659203533280545961) * 51539607552000000000000 = (-57108659203533280545961 : Int) * 1 * (103079215104000000000000) := by decide +kernel
      have he902 : N3.frac (2) 1 * N3.frac (-57108659203533280545961) 103079215104000000000000 = N3.frac (-57108659203533280545961) 51539607552000000000000 := N3.mul he898 he899 he900 he901
      have he903 : (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v))).hi = N3.frac (-57108659203533280545961) 51539607552000000000000 := he897.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he885).trans he902)
      have he904 : (1006632960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he905 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have he906 : (1006632960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he907 : ((-7874001577858043533856570302161967 : Int) * 51539607552000000000000 - (-57108659203533280545961 : Int) * 1006632960000000000000000000000000) * 1006632960000000000000000000000000 = (-6758598077789034148193269520911967 : Int) * 1006632960000000000000000000000000 * 51539607552000000000000 := by decide +kernel
      have he908 : N3.frac (-7874001577858043533856570302161967) 1006632960000000000000000000000000 - N3.frac (-57108659203533280545961) 51539607552000000000000 = N3.frac (-6758598077789034148193269520911967) 1006632960000000000000000000000000 := N3.sub he904 he905 he906 he907
      have he909 : (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))))) (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v)))).lo = N3.frac (-6758598077789034148193269520911967) 1006632960000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he867 he903).trans he908
      have he910 : (251658240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he911 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have he912 : (251658240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he913 : ((-1968500391510996694261851402613787 : Int) * 25769803776000000000000 - (-28554329604246416685829 : Int) * 251658240000000000000000000000000) * 251658240000000000000000000000000 = (-1689649516469527781314302574488787 : Int) * 251658240000000000000000000000000 * 25769803776000000000000 := by decide +kernel
      have he914 : N3.frac (-1968500391510996694261851402613787) 251658240000000000000000000000000 - N3.frac (-28554329604246416685829) 25769803776000000000000 = N3.frac (-1689649516469527781314302574488787) 251658240000000000000000000000000 := N3.sub he910 he911 he912 he913
      have he915 : (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))))) (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v)))).hi = N3.frac (-1689649516469527781314302574488787) 251658240000000000000000000000000 := (congrArg₂ (fun x y : Rat => x - y) he873 he896).trans he914
      have he916 : (q11EdgeEndpoint0082W).lo = N3.frac (-6758598077789034148193269520911967) 1006632960000000000000000000000000 := by simp only [q11EdgeEndpoint0082W, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he917 : (q11EdgeEndpoint0082W).hi = N3.frac (-1689649516469527781314302574488787) 251658240000000000000000000000000 := by simp only [q11EdgeEndpoint0082W, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      unfold q11QIFields082
      constructor
      · change (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))))) (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v)))).lo = (q11EdgeEndpoint0082W).lo
        exact he909.trans he916.symm
      · change (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P08.g)) (QI.sub (q11EdgeEndpoint0082E0.g) (q11EdgeEndpoint0082E2.g))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082X) (q11EdgeGlobals082L11)) (QI.sub (q11EdgeEndpoint0082F00.g) (q11EdgeEndpoint0082E0.g))) (QI.add (QI.pt ((1 / 2 : Rat))) (QI.smul ((1 / 2 : Rat)) (q11EdgeGlobals082L2))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (q11EdgeEndpoint0082P00.g) (q11EdgeEndpoint0082P01.g)))) (QI.smul (q11RhoPQ 1) (QI.sub (q11EdgeEndpoint0082P01.g) (q11EdgeEndpoint0082P02.g)))) (QI.smul (q11RhoPQ 2) (QI.sub (q11EdgeEndpoint0082P02.g) (q11EdgeEndpoint0082P03.g)))) (QI.smul (q11RhoPQ 3) (QI.sub (q11EdgeEndpoint0082P03.g) (q11EdgeEndpoint0082P04.g)))) (QI.smul (q11RhoPQ 4) (QI.sub (q11EdgeEndpoint0082P04.g) (q11EdgeEndpoint0082P05.g)))) (QI.smul (q11RhoPQ 5) (QI.sub (q11EdgeEndpoint0082P05.g) (q11EdgeEndpoint0082P06.g)))) (QI.smul (q11RhoPQ 6) (QI.sub (q11EdgeEndpoint0082P06.g) (q11EdgeEndpoint0082P07.g)))) (QI.smul (q11RhoPQ 7) (QI.sub (q11EdgeEndpoint0082P07.g) (q11EdgeEndpoint0082P08.g)))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (q11EdgeEndpoint0082F01.g) (q11EdgeEndpoint0082F00.g)))) (QI.smul (q11RhoFQ 1) (QI.sub (q11EdgeEndpoint0082F02.g) (q11EdgeEndpoint0082F01.g)))) (QI.smul (q11RhoFQ 2) (QI.sub (q11EdgeEndpoint0082F03.g) (q11EdgeEndpoint0082F02.g)))) (QI.smul (q11RhoFQ 3) (QI.sub (q11EdgeEndpoint0082F04.g) (q11EdgeEndpoint0082F03.g))))) (QI.smul ((2 : Rat)) (QI.sub (q11EdgeGlobals082MLC) (q11LiteralEndpoint0082FS48.v)))).hi = (q11EdgeEndpoint0082W).hi
        exact he915.trans he917.symm)
theorem q11EdgeEndpoint0082DCore_exact : q11DIcore q11EdgeEndpoint0082Xp q11EdgeEndpoint0082Yp q11EdgeEndpoint0082PE q11EdgeEndpoint0082FE q11EdgeEndpoint0082E0 q11EdgeEndpoint0082E2 q11LiteralEndpoint0082FS48 = q11EdgeEndpoint0082D := by
  exact q11DICore082_exact q11EdgeEndpoint0082Xp q11EdgeEndpoint0082Yp q11EdgeEndpoint0082PE q11EdgeEndpoint0082FE q11EdgeEndpoint0082E0 q11EdgeEndpoint0082E2 q11LiteralEndpoint0082FS48 q11EdgeGlobals082L11 q11EdgeEndpoint0082D
    q11EdgeGlobals082L11_eq (by
      have he1 : (0 : Rat) = N3.frac (0) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div]
      have he2 : (QI.pt ((0 : Rat))).lo = N3.frac (0) 1 := by simpa only [QI.pt] using he1
      have he3 : (QI.pt ((0 : Rat))).hi = N3.frac (0) 1 := by simpa only [QI.pt] using he1
      have he4 : (1 / 2 : Rat) = N3.frac (1) 2 := by simp only [div_one, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he5 : (2 : Rat) = N3.frac (2) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, div_one]
      have he6 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he7 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he8 : (28 : Int) * 750000000000 = (7 : Int) * 3000000000000 := by decide +kernel
      have he9 : N3.frac 28 3000000000000 = N3.frac (7) 750000000000 := N3.eq he6 he7 he8
      have he10 : (28 : Rat) / 3000000000000 = N3.frac (7) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he9
      have he11 : (1 : Rat) / 8 = N3.frac (1) 8 := by simp only [div_one, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he12 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he13 : (1 : Int) ≠ 0 := by decide +kernel
      have he14 : (8 : Int) ≠ 0 := by decide +kernel
      have he15 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he16 : (7 : Int) * (8) * 93750000000 = (7 : Int) * 750000000000 * (1) := by decide +kernel
      have he17 : N3.frac (7) 750000000000 / N3.frac (1) 8 = N3.frac (7) 93750000000 := N3.div he12 he13 he14 he15 he16
      have he18 : (((28 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (7) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he10 he11).trans he17
      have he19 : q11RhoPQ 0 = N3.frac (7) 93750000000 := by change (((28 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he18
      have he20 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he21 : (1 : Int) ≠ 0 := by decide +kernel
      have he22 : (0 : Int) * 1 = (0 : Int) * 3000000000000 := by decide +kernel
      have he23 : N3.frac 0 3000000000000 = N3.frac (0) 1 := N3.eq he20 he21 he22
      have he24 : (0 : Rat) / 3000000000000 = N3.frac (0) 1 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he23
      have he25 : (1 : Int) ≠ 0 := by decide +kernel
      have he26 : (1 : Int) ≠ 0 := by decide +kernel
      have he27 : (8 : Int) ≠ 0 := by decide +kernel
      have he28 : (1 : Int) ≠ 0 := by decide +kernel
      have he29 : (0 : Int) * (8) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he30 : N3.frac (0) 1 / N3.frac (1) 8 = N3.frac (0) 1 := N3.div he25 he26 he27 he28 he29
      have he31 : (((0 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x / y) he24 he11).trans he30
      have he32 : q11RhoPQ 1 = N3.frac (0) 1 := by change (((0 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he31
      have he33 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he34 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have he35 : (107702656325 : Int) * 120000000000 = (4308106253 : Int) * 3000000000000 := by decide +kernel
      have he36 : N3.frac 107702656325 3000000000000 = N3.frac (4308106253) 120000000000 := N3.eq he33 he34 he35
      have he37 : (107702656325 : Rat) / 3000000000000 = N3.frac (4308106253) 120000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he36
      have he38 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have he39 : (1 : Int) ≠ 0 := by decide +kernel
      have he40 : (8 : Int) ≠ 0 := by decide +kernel
      have he41 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he42 : (4308106253 : Int) * (8) * 15000000000 = (4308106253 : Int) * 120000000000 * (1) := by decide +kernel
      have he43 : N3.frac (4308106253) 120000000000 / N3.frac (1) 8 = N3.frac (4308106253) 15000000000 := N3.div he38 he39 he40 he41 he42
      have he44 : (((107702656325 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (4308106253) 15000000000 := (congrArg₂ (fun x y : Rat => x / y) he37 he11).trans he43
      have he45 : q11RhoPQ 2 = N3.frac (4308106253) 15000000000 := by change (((107702656325 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he44
      have he46 : (206939134529 : Rat) / 3000000000000 = N3.frac (206939134529) 3000000000000 := by simp only [zero_div, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he47 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he48 : (1 : Int) ≠ 0 := by decide +kernel
      have he49 : (8 : Int) ≠ 0 := by decide +kernel
      have he50 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he51 : (206939134529 : Int) * (8) * 375000000000 = (206939134529 : Int) * 3000000000000 * (1) := by decide +kernel
      have he52 : N3.frac (206939134529) 3000000000000 / N3.frac (1) 8 = N3.frac (206939134529) 375000000000 := N3.div he47 he48 he49 he50 he51
      have he53 : (((206939134529 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (206939134529) 375000000000 := (congrArg₂ (fun x y : Rat => x / y) he46 he11).trans he52
      have he54 : q11RhoPQ 3 = N3.frac (206939134529) 375000000000 := by change (((206939134529 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he53
      have he55 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he56 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have he57 : (260854191850 : Int) * 60000000000 = (5217083837 : Int) * 3000000000000 := by decide +kernel
      have he58 : N3.frac 260854191850 3000000000000 = N3.frac (5217083837) 60000000000 := N3.eq he55 he56 he57
      have he59 : (260854191850 : Rat) / 3000000000000 = N3.frac (5217083837) 60000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he58
      have he60 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have he61 : (1 : Int) ≠ 0 := by decide +kernel
      have he62 : (8 : Int) ≠ 0 := by decide +kernel
      have he63 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he64 : (5217083837 : Int) * (8) * 7500000000 = (5217083837 : Int) * 60000000000 * (1) := by decide +kernel
      have he65 : N3.frac (5217083837) 60000000000 / N3.frac (1) 8 = N3.frac (5217083837) 7500000000 := N3.div he60 he61 he62 he63 he64
      have he66 : (((260854191850 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (5217083837) 7500000000 := (congrArg₂ (fun x y : Rat => x / y) he59 he11).trans he65
      have he67 : q11RhoPQ 4 = N3.frac (5217083837) 7500000000 := by change (((260854191850 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he66
      have he68 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he69 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he70 : (321658806124 : Int) * 750000000000 = (80414701531 : Int) * 3000000000000 := by decide +kernel
      have he71 : N3.frac 321658806124 3000000000000 = N3.frac (80414701531) 750000000000 := N3.eq he68 he69 he70
      have he72 : (321658806124 : Rat) / 3000000000000 = N3.frac (80414701531) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he71
      have he73 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he74 : (1 : Int) ≠ 0 := by decide +kernel
      have he75 : (8 : Int) ≠ 0 := by decide +kernel
      have he76 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he77 : (80414701531 : Int) * (8) * 93750000000 = (80414701531 : Int) * 750000000000 * (1) := by decide +kernel
      have he78 : N3.frac (80414701531) 750000000000 / N3.frac (1) 8 = N3.frac (80414701531) 93750000000 := N3.div he73 he74 he75 he76 he77
      have he79 : (((321658806124 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (80414701531) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he72 he11).trans he78
      have he80 : q11RhoPQ 5 = N3.frac (80414701531) 93750000000 := by change (((321658806124 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he79
      have he81 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he82 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he83 : (374999999996 : Int) * 750000000000 = (93749999999 : Int) * 3000000000000 := by decide +kernel
      have he84 : N3.frac 374999999996 3000000000000 = N3.frac (93749999999) 750000000000 := N3.eq he81 he82 he83
      have he85 : (374999999996 : Rat) / 3000000000000 = N3.frac (93749999999) 750000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he84
      have he86 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he87 : (1 : Int) ≠ 0 := by decide +kernel
      have he88 : (8 : Int) ≠ 0 := by decide +kernel
      have he89 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he90 : (93749999999 : Int) * (8) * 93750000000 = (93749999999 : Int) * 750000000000 * (1) := by decide +kernel
      have he91 : N3.frac (93749999999) 750000000000 / N3.frac (1) 8 = N3.frac (93749999999) 93750000000 := N3.div he86 he87 he88 he89 he90
      have he92 : (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = N3.frac (93749999999) 93750000000 := (congrArg₂ (fun x y : Rat => x / y) he85 he11).trans he91
      have he93 : q11RhoPQ 6 = N3.frac (93749999999) 93750000000 := by change (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he92
      have he94 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he95 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have he96 : (374999999996 : Int) * 750000000000 = (93749999999 : Int) * 3000000000000 := by decide +kernel
      have he97 : N3.frac 374999999996 3000000000000 = N3.frac (93749999999) 750000000000 := N3.eq he94 he95 he96
      have he98 : q11RhoPQ 7 = N3.frac (93749999999) 93750000000 := by change (((374999999996 : Rat) / 3000000000000) / ((1 : Rat) / 8)) = _; exact he92
      have he99 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he100 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he101 : (2334546252656 : Int) * 187500000000 = (145909140791 : Int) * 3000000000000 := by decide +kernel
      have he102 : N3.frac 2334546252656 3000000000000 = N3.frac (145909140791) 187500000000 := N3.eq he99 he100 he101
      have he103 : (2334546252656 : Rat) / 3000000000000 = N3.frac (145909140791) 187500000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he102
      have he104 : (1 : Rat) = N3.frac (1) 1 := by simp only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, div_one]
      have he105 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he106 : (1 : Int) ≠ 0 := by decide +kernel
      have he107 : (1 : Int) ≠ 0 := by decide +kernel
      have he108 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he109 : (145909140791 : Int) * (1) * 187500000000 = (145909140791 : Int) * 187500000000 * (1) := by decide +kernel
      have he110 : N3.frac (145909140791) 187500000000 / N3.frac (1) 1 = N3.frac (145909140791) 187500000000 := N3.div he105 he106 he107 he108 he109
      have he111 : (((2334546252656 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (145909140791) 187500000000 := (congrArg₂ (fun x y : Rat => x / y) he103 he104).trans he110
      have he112 : q11RhoFQ 0 = N3.frac (145909140791) 187500000000 := by change (((2334546252656 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he111
      have he113 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he114 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he115 : (652078675810 : Int) * 300000000000 = (65207867581 : Int) * 3000000000000 := by decide +kernel
      have he116 : N3.frac 652078675810 3000000000000 = N3.frac (65207867581) 300000000000 := N3.eq he113 he114 he115
      have he117 : (652078675810 : Rat) / 3000000000000 = N3.frac (65207867581) 300000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he116
      have he118 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he119 : (1 : Int) ≠ 0 := by decide +kernel
      have he120 : (1 : Int) ≠ 0 := by decide +kernel
      have he121 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he122 : (65207867581 : Int) * (1) * 300000000000 = (65207867581 : Int) * 300000000000 * (1) := by decide +kernel
      have he123 : N3.frac (65207867581) 300000000000 / N3.frac (1) 1 = N3.frac (65207867581) 300000000000 := N3.div he118 he119 he120 he121 he122
      have he124 : (((652078675810 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (65207867581) 300000000000 := (congrArg₂ (fun x y : Rat => x / y) he117 he104).trans he123
      have he125 : q11RhoFQ 1 = N3.frac (65207867581) 300000000000 := by change (((652078675810 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he124
      have he126 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he127 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he128 : (13375071534 : Int) * 500000000000 = (2229178589 : Int) * 3000000000000 := by decide +kernel
      have he129 : N3.frac 13375071534 3000000000000 = N3.frac (2229178589) 500000000000 := N3.eq he126 he127 he128
      have he130 : (13375071534 : Rat) / 3000000000000 = N3.frac (2229178589) 500000000000 := by simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg] using he129
      have he131 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he132 : (1 : Int) ≠ 0 := by decide +kernel
      have he133 : (1 : Int) ≠ 0 := by decide +kernel
      have he134 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he135 : (2229178589 : Int) * (1) * 500000000000 = (2229178589 : Int) * 500000000000 * (1) := by decide +kernel
      have he136 : N3.frac (2229178589) 500000000000 / N3.frac (1) 1 = N3.frac (2229178589) 500000000000 := N3.div he131 he132 he133 he134 he135
      have he137 : (((13375071534 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (2229178589) 500000000000 := (congrArg₂ (fun x y : Rat => x / y) he130 he104).trans he136
      have he138 : q11RhoFQ 2 = N3.frac (2229178589) 500000000000 := by change (((13375071534 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he137
      have he139 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have he140 : (1 : Int) ≠ 0 := by decide +kernel
      have he141 : (0 : Int) * 1 = (0 : Int) * 3000000000000 := by decide +kernel
      have he142 : N3.frac 0 3000000000000 = N3.frac (0) 1 := N3.eq he139 he140 he141
      have he143 : (1 : Int) ≠ 0 := by decide +kernel
      have he144 : (1 : Int) ≠ 0 := by decide +kernel
      have he145 : (1 : Int) ≠ 0 := by decide +kernel
      have he146 : (1 : Int) ≠ 0 := by decide +kernel
      have he147 : (0 : Int) * (1) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he148 : N3.frac (0) 1 / N3.frac (1) 1 = N3.frac (0) 1 := N3.div he143 he144 he145 he146 he147
      have he149 : (((0 : Rat) / 3000000000000) / ((1 : Rat))) = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x / y) he24 he104).trans he148
      have he150 : q11RhoFQ 3 = N3.frac (0) 1 := by change (((0 : Rat) / 3000000000000) / ((1 : Rat))) = _; exact he149
      have he151 : (q11EdgeGlobals082L11).lo = N3.frac (1257187716482548928405104471) 524288000000000000000000000 := by simp only [q11EdgeGlobals082L11, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he152 : (q11EdgeGlobals082L11).hi = N3.frac (157148464642155793327314923) 65536000000000000000000000 := by simp only [q11EdgeGlobals082L11, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he153 : (q11EdgeGlobals082L2).lo = N3.frac (693147180559945309417) 1000000000000000000000 := by simp only [q11EdgeGlobals082L2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he154 : (q11EdgeGlobals082L2).hi = N3.frac (346573590279972654709) 500000000000000000000 := by simp only [q11EdgeGlobals082L2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he155 : (q11EdgeGlobals082MLC).lo = N3.frac (4462013570425458314171) 51539607552000000000000 := by simp only [q11EdgeGlobals082MLC, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he156 : (q11EdgeGlobals082MLC).hi = N3.frac (8924027140935469454039) 103079215104000000000000 := by simp only [q11EdgeGlobals082MLC, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he157 : q11EdgeEndpoint0082X = N3.frac (1504) 625 := by simp only [q11EdgeEndpoint0082X, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he158 : q11EdgeEndpoint0082Xp = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082Xp, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he159 : q11EdgeEndpoint0082Yp = N3.frac (229) 200 := by simp only [q11EdgeEndpoint0082Yp, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he160 : (q11LiteralEndpoint0082FS48.d).lo = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he161 : (q11LiteralEndpoint0082FS48.d).hi = N3.frac (0) 1 := by simp only [q11LiteralEndpoint0082FS48, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he162 : (q11EdgeEndpoint0082P00.l).lo = N3.frac (422454448111) 549755813888 := by simp only [q11EdgeEndpoint0082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he163 : (q11EdgeEndpoint0082P00.l).hi = N3.frac (844908896223) 1099511627776 := by simp only [q11EdgeEndpoint0082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he164 : (0 : Int) < 1 := by decide +kernel
      have he165 : (0 : Int) < 1 := by decide +kernel
      have he166 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he167 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he165 he164 he166)
      have he168 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P00.l).lo) := by simp only [QI.smul, if_pos he167]
      have he169 : (1 : Int) ≠ 0 := by decide +kernel
      have he170 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he171 : (1 : Int) ≠ 0 := by decide +kernel
      have he172 : (0 : Int) * (422454448111) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he173 : N3.frac (0) 1 * N3.frac (422454448111) 549755813888 = N3.frac (0) 1 := N3.mul he169 he170 he171 he172
      have he174 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)).lo = N3.frac (0) 1 := he168.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he162).trans he173)
      have he175 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P00.l).hi) := by simp only [QI.smul, if_pos he167]
      have he176 : (1 : Int) ≠ 0 := by decide +kernel
      have he177 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he178 : (1 : Int) ≠ 0 := by decide +kernel
      have he179 : (0 : Int) * (844908896223) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he180 : N3.frac (0) 1 * N3.frac (844908896223) 1099511627776 = N3.frac (0) 1 := N3.mul he176 he177 he178 he179
      have he181 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)).hi = N3.frac (0) 1 := he175.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he163).trans he180)
      have he182 : (q11EdgeEndpoint0082P00.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he183 : (q11EdgeEndpoint0082P00.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he184 : (0 : Int) < 200 := by decide +kernel
      have he185 : (0 : Int) < 1 := by decide +kernel
      have he186 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he187 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he185 he184 he186)
      have he188 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P00.a).lo) := by simp only [QI.smul, if_pos he187]
      have he189 : (200 : Int) ≠ 0 := by decide +kernel
      have he190 : (1 : Int) ≠ 0 := by decide +kernel
      have he191 : (1 : Int) ≠ 0 := by decide +kernel
      have he192 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he193 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he189 he190 he191 he192
      have he194 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a)).lo = N3.frac (0) 1 := he188.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he182).trans he193)
      have he195 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P00.a).hi) := by simp only [QI.smul, if_pos he187]
      have he196 : (200 : Int) ≠ 0 := by decide +kernel
      have he197 : (1 : Int) ≠ 0 := by decide +kernel
      have he198 : (1 : Int) ≠ 0 := by decide +kernel
      have he199 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he200 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he196 he197 he198 he199
      have he201 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a)).hi = N3.frac (0) 1 := he195.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he183).trans he200)
      have he202 : (1 : Int) ≠ 0 := by decide +kernel
      have he203 : (1 : Int) ≠ 0 := by decide +kernel
      have he204 : (1 : Int) ≠ 0 := by decide +kernel
      have he205 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he206 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he202 he203 he204 he205
      have he207 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he174 he194).trans he206
      have he208 : (1 : Int) ≠ 0 := by decide +kernel
      have he209 : (1 : Int) ≠ 0 := by decide +kernel
      have he210 : (1 : Int) ≠ 0 := by decide +kernel
      have he211 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he212 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he208 he209 he210 he211
      have he213 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he181 he201).trans he212
      have he214 : (q11EdgeEndpoint0082P01.l).lo = N3.frac (194812902467) 274877906944 := by simp only [q11EdgeEndpoint0082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he215 : (q11EdgeEndpoint0082P01.l).hi = N3.frac (779251609869) 1099511627776 := by simp only [q11EdgeEndpoint0082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he216 : (0 : Int) < 1 := by decide +kernel
      have he217 : (0 : Int) < 1 := by decide +kernel
      have he218 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he219 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he217 he216 he218)
      have he220 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P01.l).lo) := by simp only [QI.smul, if_pos he219]
      have he221 : (1 : Int) ≠ 0 := by decide +kernel
      have he222 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he223 : (1 : Int) ≠ 0 := by decide +kernel
      have he224 : (0 : Int) * (194812902467) * 1 = (0 : Int) * 1 * (274877906944) := by decide +kernel
      have he225 : N3.frac (0) 1 * N3.frac (194812902467) 274877906944 = N3.frac (0) 1 := N3.mul he221 he222 he223 he224
      have he226 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)).lo = N3.frac (0) 1 := he220.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he214).trans he225)
      have he227 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P01.l).hi) := by simp only [QI.smul, if_pos he219]
      have he228 : (1 : Int) ≠ 0 := by decide +kernel
      have he229 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he230 : (1 : Int) ≠ 0 := by decide +kernel
      have he231 : (0 : Int) * (779251609869) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he232 : N3.frac (0) 1 * N3.frac (779251609869) 1099511627776 = N3.frac (0) 1 := N3.mul he228 he229 he230 he231
      have he233 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)).hi = N3.frac (0) 1 := he227.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he215).trans he232)
      have he234 : (q11EdgeEndpoint0082P01.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he235 : (q11EdgeEndpoint0082P01.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he236 : (0 : Int) < 200 := by decide +kernel
      have he237 : (0 : Int) < 1 := by decide +kernel
      have he238 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he239 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he237 he236 he238)
      have he240 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P01.a).lo) := by simp only [QI.smul, if_pos he239]
      have he241 : (200 : Int) ≠ 0 := by decide +kernel
      have he242 : (1 : Int) ≠ 0 := by decide +kernel
      have he243 : (1 : Int) ≠ 0 := by decide +kernel
      have he244 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he245 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he241 he242 he243 he244
      have he246 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)).lo = N3.frac (0) 1 := he240.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he234).trans he245)
      have he247 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P01.a).hi) := by simp only [QI.smul, if_pos he239]
      have he248 : (200 : Int) ≠ 0 := by decide +kernel
      have he249 : (1 : Int) ≠ 0 := by decide +kernel
      have he250 : (1 : Int) ≠ 0 := by decide +kernel
      have he251 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he252 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he248 he249 he250 he251
      have he253 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)).hi = N3.frac (0) 1 := he247.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he235).trans he252)
      have he254 : (1 : Int) ≠ 0 := by decide +kernel
      have he255 : (1 : Int) ≠ 0 := by decide +kernel
      have he256 : (1 : Int) ≠ 0 := by decide +kernel
      have he257 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he258 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he254 he255 he256 he257
      have he259 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he226 he246).trans he258
      have he260 : (1 : Int) ≠ 0 := by decide +kernel
      have he261 : (1 : Int) ≠ 0 := by decide +kernel
      have he262 : (1 : Int) ≠ 0 := by decide +kernel
      have he263 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he264 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he260 he261 he262 he263
      have he265 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he233 he253).trans he264
      have he266 : (q11EdgeEndpoint0082P02.l).lo = N3.frac (709423205593) 1099511627776 := by simp only [q11EdgeEndpoint0082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he267 : (q11EdgeEndpoint0082P02.l).hi = N3.frac (354711602797) 549755813888 := by simp only [q11EdgeEndpoint0082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he268 : (0 : Int) < 1 := by decide +kernel
      have he269 : (0 : Int) < 1 := by decide +kernel
      have he270 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he271 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he269 he268 he270)
      have he272 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P02.l).lo) := by simp only [QI.smul, if_pos he271]
      have he273 : (1 : Int) ≠ 0 := by decide +kernel
      have he274 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he275 : (1 : Int) ≠ 0 := by decide +kernel
      have he276 : (0 : Int) * (709423205593) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he277 : N3.frac (0) 1 * N3.frac (709423205593) 1099511627776 = N3.frac (0) 1 := N3.mul he273 he274 he275 he276
      have he278 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)).lo = N3.frac (0) 1 := he272.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he266).trans he277)
      have he279 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P02.l).hi) := by simp only [QI.smul, if_pos he271]
      have he280 : (1 : Int) ≠ 0 := by decide +kernel
      have he281 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he282 : (1 : Int) ≠ 0 := by decide +kernel
      have he283 : (0 : Int) * (354711602797) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he284 : N3.frac (0) 1 * N3.frac (354711602797) 549755813888 = N3.frac (0) 1 := N3.mul he280 he281 he282 he283
      have he285 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)).hi = N3.frac (0) 1 := he279.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he267).trans he284)
      have he286 : (q11EdgeEndpoint0082P02.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he287 : (q11EdgeEndpoint0082P02.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he288 : (0 : Int) < 200 := by decide +kernel
      have he289 : (0 : Int) < 1 := by decide +kernel
      have he290 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he291 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he289 he288 he290)
      have he292 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P02.a).lo) := by simp only [QI.smul, if_pos he291]
      have he293 : (200 : Int) ≠ 0 := by decide +kernel
      have he294 : (1 : Int) ≠ 0 := by decide +kernel
      have he295 : (1 : Int) ≠ 0 := by decide +kernel
      have he296 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he297 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he293 he294 he295 he296
      have he298 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)).lo = N3.frac (0) 1 := he292.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he286).trans he297)
      have he299 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P02.a).hi) := by simp only [QI.smul, if_pos he291]
      have he300 : (200 : Int) ≠ 0 := by decide +kernel
      have he301 : (1 : Int) ≠ 0 := by decide +kernel
      have he302 : (1 : Int) ≠ 0 := by decide +kernel
      have he303 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he304 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he300 he301 he302 he303
      have he305 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)).hi = N3.frac (0) 1 := he299.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he287).trans he304)
      have he306 : (1 : Int) ≠ 0 := by decide +kernel
      have he307 : (1 : Int) ≠ 0 := by decide +kernel
      have he308 : (1 : Int) ≠ 0 := by decide +kernel
      have he309 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he310 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he306 he307 he308 he309
      have he311 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he278 he298).trans he310
      have he312 : (1 : Int) ≠ 0 := by decide +kernel
      have he313 : (1 : Int) ≠ 0 := by decide +kernel
      have he314 : (1 : Int) ≠ 0 := by decide +kernel
      have he315 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he316 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he312 he313 he314 he315
      have he317 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he285 he305).trans he316
      have he318 : (q11EdgeEndpoint0082P03.l).lo = N3.frac (634857543303) 1099511627776 := by simp only [q11EdgeEndpoint0082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he319 : (q11EdgeEndpoint0082P03.l).hi = N3.frac (1269715086611) 2199023255552 := by simp only [q11EdgeEndpoint0082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he320 : (0 : Int) < 1 := by decide +kernel
      have he321 : (0 : Int) < 1 := by decide +kernel
      have he322 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he323 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he321 he320 he322)
      have he324 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P03.l).lo) := by simp only [QI.smul, if_pos he323]
      have he325 : (1 : Int) ≠ 0 := by decide +kernel
      have he326 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he327 : (1 : Int) ≠ 0 := by decide +kernel
      have he328 : (0 : Int) * (634857543303) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he329 : N3.frac (0) 1 * N3.frac (634857543303) 1099511627776 = N3.frac (0) 1 := N3.mul he325 he326 he327 he328
      have he330 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)).lo = N3.frac (0) 1 := he324.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he318).trans he329)
      have he331 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P03.l).hi) := by simp only [QI.smul, if_pos he323]
      have he332 : (1 : Int) ≠ 0 := by decide +kernel
      have he333 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he334 : (1 : Int) ≠ 0 := by decide +kernel
      have he335 : (0 : Int) * (1269715086611) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he336 : N3.frac (0) 1 * N3.frac (1269715086611) 2199023255552 = N3.frac (0) 1 := N3.mul he332 he333 he334 he335
      have he337 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)).hi = N3.frac (0) 1 := he331.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he319).trans he336)
      have he338 : (q11EdgeEndpoint0082P03.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he339 : (q11EdgeEndpoint0082P03.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he340 : (0 : Int) < 200 := by decide +kernel
      have he341 : (0 : Int) < 1 := by decide +kernel
      have he342 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he343 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he341 he340 he342)
      have he344 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P03.a).lo) := by simp only [QI.smul, if_pos he343]
      have he345 : (200 : Int) ≠ 0 := by decide +kernel
      have he346 : (1 : Int) ≠ 0 := by decide +kernel
      have he347 : (1 : Int) ≠ 0 := by decide +kernel
      have he348 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he349 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he345 he346 he347 he348
      have he350 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)).lo = N3.frac (0) 1 := he344.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he338).trans he349)
      have he351 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P03.a).hi) := by simp only [QI.smul, if_pos he343]
      have he352 : (200 : Int) ≠ 0 := by decide +kernel
      have he353 : (1 : Int) ≠ 0 := by decide +kernel
      have he354 : (1 : Int) ≠ 0 := by decide +kernel
      have he355 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he356 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he352 he353 he354 he355
      have he357 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)).hi = N3.frac (0) 1 := he351.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he339).trans he356)
      have he358 : (1 : Int) ≠ 0 := by decide +kernel
      have he359 : (1 : Int) ≠ 0 := by decide +kernel
      have he360 : (1 : Int) ≠ 0 := by decide +kernel
      have he361 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he362 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he358 he359 he360 he361
      have he363 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he330 he350).trans he362
      have he364 : (1 : Int) ≠ 0 := by decide +kernel
      have he365 : (1 : Int) ≠ 0 := by decide +kernel
      have he366 : (1 : Int) ≠ 0 := by decide +kernel
      have he367 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he368 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he364 he365 he366 he367
      have he369 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he337 he357).trans he368
      have he370 : (q11EdgeEndpoint0082P04.l).lo = N3.frac (277432387123) 549755813888 := by simp only [q11EdgeEndpoint0082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he371 : (q11EdgeEndpoint0082P04.l).hi = N3.frac (554864774989) 1099511627776 := by simp only [q11EdgeEndpoint0082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he372 : (0 : Int) < 1 := by decide +kernel
      have he373 : (0 : Int) < 1 := by decide +kernel
      have he374 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he375 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he373 he372 he374)
      have he376 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P04.l).lo) := by simp only [QI.smul, if_pos he375]
      have he377 : (1 : Int) ≠ 0 := by decide +kernel
      have he378 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he379 : (1 : Int) ≠ 0 := by decide +kernel
      have he380 : (0 : Int) * (277432387123) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he381 : N3.frac (0) 1 * N3.frac (277432387123) 549755813888 = N3.frac (0) 1 := N3.mul he377 he378 he379 he380
      have he382 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)).lo = N3.frac (0) 1 := he376.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he370).trans he381)
      have he383 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P04.l).hi) := by simp only [QI.smul, if_pos he375]
      have he384 : (1 : Int) ≠ 0 := by decide +kernel
      have he385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he386 : (1 : Int) ≠ 0 := by decide +kernel
      have he387 : (0 : Int) * (554864774989) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he388 : N3.frac (0) 1 * N3.frac (554864774989) 1099511627776 = N3.frac (0) 1 := N3.mul he384 he385 he386 he387
      have he389 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)).hi = N3.frac (0) 1 := he383.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he371).trans he388)
      have he390 : (q11EdgeEndpoint0082P04.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he391 : (q11EdgeEndpoint0082P04.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he392 : (0 : Int) < 200 := by decide +kernel
      have he393 : (0 : Int) < 1 := by decide +kernel
      have he394 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he395 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he393 he392 he394)
      have he396 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P04.a).lo) := by simp only [QI.smul, if_pos he395]
      have he397 : (200 : Int) ≠ 0 := by decide +kernel
      have he398 : (1 : Int) ≠ 0 := by decide +kernel
      have he399 : (1 : Int) ≠ 0 := by decide +kernel
      have he400 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he401 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he397 he398 he399 he400
      have he402 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)).lo = N3.frac (0) 1 := he396.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he390).trans he401)
      have he403 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P04.a).hi) := by simp only [QI.smul, if_pos he395]
      have he404 : (200 : Int) ≠ 0 := by decide +kernel
      have he405 : (1 : Int) ≠ 0 := by decide +kernel
      have he406 : (1 : Int) ≠ 0 := by decide +kernel
      have he407 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he408 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he404 he405 he406 he407
      have he409 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)).hi = N3.frac (0) 1 := he403.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he391).trans he408)
      have he410 : (1 : Int) ≠ 0 := by decide +kernel
      have he411 : (1 : Int) ≠ 0 := by decide +kernel
      have he412 : (1 : Int) ≠ 0 := by decide +kernel
      have he413 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he414 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he410 he411 he412 he413
      have he415 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he382 he402).trans he414
      have he416 : (1 : Int) ≠ 0 := by decide +kernel
      have he417 : (1 : Int) ≠ 0 := by decide +kernel
      have he418 : (1 : Int) ≠ 0 := by decide +kernel
      have he419 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he420 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he416 he417 he418 he419
      have he421 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he389 he409).trans he420
      have he422 : (q11EdgeEndpoint0082P05.l).lo = N3.frac (117148112261) 274877906944 := by simp only [q11EdgeEndpoint0082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he423 : (q11EdgeEndpoint0082P05.l).hi = N3.frac (468592449045) 1099511627776 := by simp only [q11EdgeEndpoint0082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he424 : (0 : Int) < 1 := by decide +kernel
      have he425 : (0 : Int) < 1 := by decide +kernel
      have he426 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he427 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he425 he424 he426)
      have he428 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P05.l).lo) := by simp only [QI.smul, if_pos he427]
      have he429 : (1 : Int) ≠ 0 := by decide +kernel
      have he430 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he431 : (1 : Int) ≠ 0 := by decide +kernel
      have he432 : (0 : Int) * (117148112261) * 1 = (0 : Int) * 1 * (274877906944) := by decide +kernel
      have he433 : N3.frac (0) 1 * N3.frac (117148112261) 274877906944 = N3.frac (0) 1 := N3.mul he429 he430 he431 he432
      have he434 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)).lo = N3.frac (0) 1 := he428.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he422).trans he433)
      have he435 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P05.l).hi) := by simp only [QI.smul, if_pos he427]
      have he436 : (1 : Int) ≠ 0 := by decide +kernel
      have he437 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he438 : (1 : Int) ≠ 0 := by decide +kernel
      have he439 : (0 : Int) * (468592449045) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he440 : N3.frac (0) 1 * N3.frac (468592449045) 1099511627776 = N3.frac (0) 1 := N3.mul he436 he437 he438 he439
      have he441 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)).hi = N3.frac (0) 1 := he435.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he423).trans he440)
      have he442 : (q11EdgeEndpoint0082P05.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he443 : (q11EdgeEndpoint0082P05.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P05, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he444 : (0 : Int) < 200 := by decide +kernel
      have he445 : (0 : Int) < 1 := by decide +kernel
      have he446 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he447 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he445 he444 he446)
      have he448 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P05.a).lo) := by simp only [QI.smul, if_pos he447]
      have he449 : (200 : Int) ≠ 0 := by decide +kernel
      have he450 : (1 : Int) ≠ 0 := by decide +kernel
      have he451 : (1 : Int) ≠ 0 := by decide +kernel
      have he452 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he453 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he449 he450 he451 he452
      have he454 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)).lo = N3.frac (0) 1 := he448.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he442).trans he453)
      have he455 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P05.a).hi) := by simp only [QI.smul, if_pos he447]
      have he456 : (200 : Int) ≠ 0 := by decide +kernel
      have he457 : (1 : Int) ≠ 0 := by decide +kernel
      have he458 : (1 : Int) ≠ 0 := by decide +kernel
      have he459 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he460 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he456 he457 he458 he459
      have he461 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)).hi = N3.frac (0) 1 := he455.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he443).trans he460)
      have he462 : (1 : Int) ≠ 0 := by decide +kernel
      have he463 : (1 : Int) ≠ 0 := by decide +kernel
      have he464 : (1 : Int) ≠ 0 := by decide +kernel
      have he465 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he466 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he462 he463 he464 he465
      have he467 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he434 he454).trans he466
      have he468 : (1 : Int) ≠ 0 := by decide +kernel
      have he469 : (1 : Int) ≠ 0 := by decide +kernel
      have he470 : (1 : Int) ≠ 0 := by decide +kernel
      have he471 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he472 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he468 he469 he470 he471
      have he473 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he441 he461).trans he472
      have he474 : (q11EdgeEndpoint0082P06.l).lo = N3.frac (749940043155) 2199023255552 := by simp only [q11EdgeEndpoint0082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he475 : (q11EdgeEndpoint0082P06.l).hi = N3.frac (749940043157) 2199023255552 := by simp only [q11EdgeEndpoint0082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he476 : (0 : Int) < 1 := by decide +kernel
      have he477 : (0 : Int) < 1 := by decide +kernel
      have he478 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he479 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he477 he476 he478)
      have he480 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P06.l).lo) := by simp only [QI.smul, if_pos he479]
      have he481 : (1 : Int) ≠ 0 := by decide +kernel
      have he482 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he483 : (1 : Int) ≠ 0 := by decide +kernel
      have he484 : (0 : Int) * (749940043155) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he485 : N3.frac (0) 1 * N3.frac (749940043155) 2199023255552 = N3.frac (0) 1 := N3.mul he481 he482 he483 he484
      have he486 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)).lo = N3.frac (0) 1 := he480.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he474).trans he485)
      have he487 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P06.l).hi) := by simp only [QI.smul, if_pos he479]
      have he488 : (1 : Int) ≠ 0 := by decide +kernel
      have he489 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he490 : (1 : Int) ≠ 0 := by decide +kernel
      have he491 : (0 : Int) * (749940043157) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he492 : N3.frac (0) 1 * N3.frac (749940043157) 2199023255552 = N3.frac (0) 1 := N3.mul he488 he489 he490 he491
      have he493 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)).hi = N3.frac (0) 1 := he487.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he475).trans he492)
      have he494 : (q11EdgeEndpoint0082P06.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he495 : (q11EdgeEndpoint0082P06.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P06, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he496 : (0 : Int) < 200 := by decide +kernel
      have he497 : (0 : Int) < 1 := by decide +kernel
      have he498 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he499 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he497 he496 he498)
      have he500 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P06.a).lo) := by simp only [QI.smul, if_pos he499]
      have he501 : (200 : Int) ≠ 0 := by decide +kernel
      have he502 : (1 : Int) ≠ 0 := by decide +kernel
      have he503 : (1 : Int) ≠ 0 := by decide +kernel
      have he504 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he505 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he501 he502 he503 he504
      have he506 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)).lo = N3.frac (0) 1 := he500.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he494).trans he505)
      have he507 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P06.a).hi) := by simp only [QI.smul, if_pos he499]
      have he508 : (200 : Int) ≠ 0 := by decide +kernel
      have he509 : (1 : Int) ≠ 0 := by decide +kernel
      have he510 : (1 : Int) ≠ 0 := by decide +kernel
      have he511 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he512 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he508 he509 he510 he511
      have he513 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)).hi = N3.frac (0) 1 := he507.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he495).trans he512)
      have he514 : (1 : Int) ≠ 0 := by decide +kernel
      have he515 : (1 : Int) ≠ 0 := by decide +kernel
      have he516 : (1 : Int) ≠ 0 := by decide +kernel
      have he517 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he518 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he514 he515 he516 he517
      have he519 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he486 he506).trans he518
      have he520 : (1 : Int) ≠ 0 := by decide +kernel
      have he521 : (1 : Int) ≠ 0 := by decide +kernel
      have he522 : (1 : Int) ≠ 0 := by decide +kernel
      have he523 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he524 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he520 he521 he522 he523
      have he525 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he493 he513).trans he524
      have he526 : (q11EdgeEndpoint0082P07.l).lo = N3.frac (136313729887) 549755813888 := by simp only [q11EdgeEndpoint0082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he527 : (q11EdgeEndpoint0082P07.l).hi = N3.frac (272627459775) 1099511627776 := by simp only [q11EdgeEndpoint0082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he528 : (0 : Int) < 1 := by decide +kernel
      have he529 : (0 : Int) < 1 := by decide +kernel
      have he530 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he531 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he529 he528 he530)
      have he532 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P07.l).lo) := by simp only [QI.smul, if_pos he531]
      have he533 : (1 : Int) ≠ 0 := by decide +kernel
      have he534 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he535 : (1 : Int) ≠ 0 := by decide +kernel
      have he536 : (0 : Int) * (136313729887) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he537 : N3.frac (0) 1 * N3.frac (136313729887) 549755813888 = N3.frac (0) 1 := N3.mul he533 he534 he535 he536
      have he538 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)).lo = N3.frac (0) 1 := he532.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he526).trans he537)
      have he539 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P07.l).hi) := by simp only [QI.smul, if_pos he531]
      have he540 : (1 : Int) ≠ 0 := by decide +kernel
      have he541 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he542 : (1 : Int) ≠ 0 := by decide +kernel
      have he543 : (0 : Int) * (272627459775) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he544 : N3.frac (0) 1 * N3.frac (272627459775) 1099511627776 = N3.frac (0) 1 := N3.mul he540 he541 he542 he543
      have he545 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)).hi = N3.frac (0) 1 := he539.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he527).trans he544)
      have he546 : (q11EdgeEndpoint0082P07.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he547 : (q11EdgeEndpoint0082P07.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P07, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he548 : (0 : Int) < 200 := by decide +kernel
      have he549 : (0 : Int) < 1 := by decide +kernel
      have he550 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he551 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he549 he548 he550)
      have he552 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P07.a).lo) := by simp only [QI.smul, if_pos he551]
      have he553 : (200 : Int) ≠ 0 := by decide +kernel
      have he554 : (1 : Int) ≠ 0 := by decide +kernel
      have he555 : (1 : Int) ≠ 0 := by decide +kernel
      have he556 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he557 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he553 he554 he555 he556
      have he558 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)).lo = N3.frac (0) 1 := he552.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he546).trans he557)
      have he559 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P07.a).hi) := by simp only [QI.smul, if_pos he551]
      have he560 : (200 : Int) ≠ 0 := by decide +kernel
      have he561 : (1 : Int) ≠ 0 := by decide +kernel
      have he562 : (1 : Int) ≠ 0 := by decide +kernel
      have he563 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he564 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he560 he561 he562 he563
      have he565 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)).hi = N3.frac (0) 1 := he559.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he547).trans he564)
      have he566 : (1 : Int) ≠ 0 := by decide +kernel
      have he567 : (1 : Int) ≠ 0 := by decide +kernel
      have he568 : (1 : Int) ≠ 0 := by decide +kernel
      have he569 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he570 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he566 he567 he568 he569
      have he571 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he538 he558).trans he570
      have he572 : (1 : Int) ≠ 0 := by decide +kernel
      have he573 : (1 : Int) ≠ 0 := by decide +kernel
      have he574 : (1 : Int) ≠ 0 := by decide +kernel
      have he575 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he576 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he572 he573 he574 he575
      have he577 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he545 he565).trans he576
      have he578 : (q11EdgeEndpoint0082P08.l).lo = N3.frac (319543874545) 2199023255552 := by simp only [q11EdgeEndpoint0082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he579 : (q11EdgeEndpoint0082P08.l).hi = N3.frac (19971492373) 137438953472 := by simp only [q11EdgeEndpoint0082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he580 : (0 : Int) < 1 := by decide +kernel
      have he581 : (0 : Int) < 1 := by decide +kernel
      have he582 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he583 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he581 he580 he582)
      have he584 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P08.l).lo) := by simp only [QI.smul, if_pos he583]
      have he585 : (1 : Int) ≠ 0 := by decide +kernel
      have he586 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he587 : (1 : Int) ≠ 0 := by decide +kernel
      have he588 : (0 : Int) * (319543874545) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he589 : N3.frac (0) 1 * N3.frac (319543874545) 2199023255552 = N3.frac (0) 1 := N3.mul he585 he586 he587 he588
      have he590 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)).lo = N3.frac (0) 1 := he584.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he578).trans he589)
      have he591 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082P08.l).hi) := by simp only [QI.smul, if_pos he583]
      have he592 : (1 : Int) ≠ 0 := by decide +kernel
      have he593 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have he594 : (1 : Int) ≠ 0 := by decide +kernel
      have he595 : (0 : Int) * (19971492373) * 1 = (0 : Int) * 1 * (137438953472) := by decide +kernel
      have he596 : N3.frac (0) 1 * N3.frac (19971492373) 137438953472 = N3.frac (0) 1 := N3.mul he592 he593 he594 he595
      have he597 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)).hi = N3.frac (0) 1 := he591.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he579).trans he596)
      have he598 : (q11EdgeEndpoint0082P08.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he599 : (q11EdgeEndpoint0082P08.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082P08, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he600 : (0 : Int) < 200 := by decide +kernel
      have he601 : (0 : Int) < 1 := by decide +kernel
      have he602 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he603 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he601 he600 he602)
      have he604 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P08.a).lo) := by simp only [QI.smul, if_pos he603]
      have he605 : (200 : Int) ≠ 0 := by decide +kernel
      have he606 : (1 : Int) ≠ 0 := by decide +kernel
      have he607 : (1 : Int) ≠ 0 := by decide +kernel
      have he608 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he609 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he605 he606 he607 he608
      have he610 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)).lo = N3.frac (0) 1 := he604.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he598).trans he609)
      have he611 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082P08.a).hi) := by simp only [QI.smul, if_pos he603]
      have he612 : (200 : Int) ≠ 0 := by decide +kernel
      have he613 : (1 : Int) ≠ 0 := by decide +kernel
      have he614 : (1 : Int) ≠ 0 := by decide +kernel
      have he615 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he616 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he612 he613 he614 he615
      have he617 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)).hi = N3.frac (0) 1 := he611.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he599).trans he616)
      have he618 : (1 : Int) ≠ 0 := by decide +kernel
      have he619 : (1 : Int) ≠ 0 := by decide +kernel
      have he620 : (1 : Int) ≠ 0 := by decide +kernel
      have he621 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he622 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he618 he619 he620 he621
      have he623 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he590 he610).trans he622
      have he624 : (1 : Int) ≠ 0 := by decide +kernel
      have he625 : (1 : Int) ≠ 0 := by decide +kernel
      have he626 : (1 : Int) ≠ 0 := by decide +kernel
      have he627 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he628 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he624 he625 he626 he627
      have he629 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he597 he617).trans he628
      have he630 : (q11EdgeEndpoint0082F00.l).lo = N3.frac (2346171340733) 2199023255552 := by simp only [q11EdgeEndpoint0082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he631 : (q11EdgeEndpoint0082F00.l).hi = N3.frac (2346171340735) 2199023255552 := by simp only [q11EdgeEndpoint0082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he632 : (0 : Int) < 1 := by decide +kernel
      have he633 : (0 : Int) < 1 := by decide +kernel
      have he634 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he635 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he633 he632 he634)
      have he636 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F00.l).lo) := by simp only [QI.smul, if_pos he635]
      have he637 : (1 : Int) ≠ 0 := by decide +kernel
      have he638 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he639 : (1 : Int) ≠ 0 := by decide +kernel
      have he640 : (0 : Int) * (2346171340733) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he641 : N3.frac (0) 1 * N3.frac (2346171340733) 2199023255552 = N3.frac (0) 1 := N3.mul he637 he638 he639 he640
      have he642 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)).lo = N3.frac (0) 1 := he636.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he630).trans he641)
      have he643 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F00.l).hi) := by simp only [QI.smul, if_pos he635]
      have he644 : (1 : Int) ≠ 0 := by decide +kernel
      have he645 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he646 : (1 : Int) ≠ 0 := by decide +kernel
      have he647 : (0 : Int) * (2346171340735) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he648 : N3.frac (0) 1 * N3.frac (2346171340735) 2199023255552 = N3.frac (0) 1 := N3.mul he644 he645 he646 he647
      have he649 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)).hi = N3.frac (0) 1 := he643.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he631).trans he648)
      have he650 : (q11EdgeEndpoint0082F00.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he651 : (q11EdgeEndpoint0082F00.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F00, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he652 : (0 : Int) < 200 := by decide +kernel
      have he653 : (0 : Int) < 1 := by decide +kernel
      have he654 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he655 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he653 he652 he654)
      have he656 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F00.a).lo) := by simp only [QI.smul, if_pos he655]
      have he657 : (200 : Int) ≠ 0 := by decide +kernel
      have he658 : (1 : Int) ≠ 0 := by decide +kernel
      have he659 : (1 : Int) ≠ 0 := by decide +kernel
      have he660 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he661 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he657 he658 he659 he660
      have he662 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)).lo = N3.frac (0) 1 := he656.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he650).trans he661)
      have he663 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F00.a).hi) := by simp only [QI.smul, if_pos he655]
      have he664 : (200 : Int) ≠ 0 := by decide +kernel
      have he665 : (1 : Int) ≠ 0 := by decide +kernel
      have he666 : (1 : Int) ≠ 0 := by decide +kernel
      have he667 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he668 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he664 he665 he666 he667
      have he669 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)).hi = N3.frac (0) 1 := he663.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he651).trans he668)
      have he670 : (1 : Int) ≠ 0 := by decide +kernel
      have he671 : (1 : Int) ≠ 0 := by decide +kernel
      have he672 : (1 : Int) ≠ 0 := by decide +kernel
      have he673 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he674 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he670 he671 he672 he673
      have he675 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he642 he662).trans he674
      have he676 : (1 : Int) ≠ 0 := by decide +kernel
      have he677 : (1 : Int) ≠ 0 := by decide +kernel
      have he678 : (1 : Int) ≠ 0 := by decide +kernel
      have he679 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he680 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he676 he677 he678 he679
      have he681 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he649 he669).trans he680
      have he682 : (q11EdgeEndpoint0082F01.l).lo = N3.frac (2996424786441) 2199023255552 := by simp only [q11EdgeEndpoint0082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he683 : (q11EdgeEndpoint0082F01.l).hi = N3.frac (2996424786443) 2199023255552 := by simp only [q11EdgeEndpoint0082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he684 : (0 : Int) < 1 := by decide +kernel
      have he685 : (0 : Int) < 1 := by decide +kernel
      have he686 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he687 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he685 he684 he686)
      have he688 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F01.l).lo) := by simp only [QI.smul, if_pos he687]
      have he689 : (1 : Int) ≠ 0 := by decide +kernel
      have he690 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he691 : (1 : Int) ≠ 0 := by decide +kernel
      have he692 : (0 : Int) * (2996424786441) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he693 : N3.frac (0) 1 * N3.frac (2996424786441) 2199023255552 = N3.frac (0) 1 := N3.mul he689 he690 he691 he692
      have he694 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)).lo = N3.frac (0) 1 := he688.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he682).trans he693)
      have he695 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F01.l).hi) := by simp only [QI.smul, if_pos he687]
      have he696 : (1 : Int) ≠ 0 := by decide +kernel
      have he697 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he698 : (1 : Int) ≠ 0 := by decide +kernel
      have he699 : (0 : Int) * (2996424786443) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he700 : N3.frac (0) 1 * N3.frac (2996424786443) 2199023255552 = N3.frac (0) 1 := N3.mul he696 he697 he698 he699
      have he701 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)).hi = N3.frac (0) 1 := he695.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he683).trans he700)
      have he702 : (q11EdgeEndpoint0082F01.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he703 : (q11EdgeEndpoint0082F01.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F01, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he704 : (0 : Int) < 200 := by decide +kernel
      have he705 : (0 : Int) < 1 := by decide +kernel
      have he706 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he707 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he705 he704 he706)
      have he708 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F01.a).lo) := by simp only [QI.smul, if_pos he707]
      have he709 : (200 : Int) ≠ 0 := by decide +kernel
      have he710 : (1 : Int) ≠ 0 := by decide +kernel
      have he711 : (1 : Int) ≠ 0 := by decide +kernel
      have he712 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he713 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he709 he710 he711 he712
      have he714 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)).lo = N3.frac (0) 1 := he708.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he702).trans he713)
      have he715 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F01.a).hi) := by simp only [QI.smul, if_pos he707]
      have he716 : (200 : Int) ≠ 0 := by decide +kernel
      have he717 : (1 : Int) ≠ 0 := by decide +kernel
      have he718 : (1 : Int) ≠ 0 := by decide +kernel
      have he719 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he720 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he716 he717 he718 he719
      have he721 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)).hi = N3.frac (0) 1 := he715.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he703).trans he720)
      have he722 : (1 : Int) ≠ 0 := by decide +kernel
      have he723 : (1 : Int) ≠ 0 := by decide +kernel
      have he724 : (1 : Int) ≠ 0 := by decide +kernel
      have he725 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he726 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he722 he723 he724 he725
      have he727 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he694 he714).trans he726
      have he728 : (1 : Int) ≠ 0 := by decide +kernel
      have he729 : (1 : Int) ≠ 0 := by decide +kernel
      have he730 : (1 : Int) ≠ 0 := by decide +kernel
      have he731 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he732 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he728 he729 he730 he731
      have he733 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he701 he721).trans he732
      have he734 : (q11EdgeEndpoint0082F02.l).lo = N3.frac (3497635494127) 2199023255552 := by simp only [q11EdgeEndpoint0082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he735 : (q11EdgeEndpoint0082F02.l).hi = N3.frac (1748817747085) 1099511627776 := by simp only [q11EdgeEndpoint0082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he736 : (0 : Int) < 1 := by decide +kernel
      have he737 : (0 : Int) < 1 := by decide +kernel
      have he738 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he739 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he737 he736 he738)
      have he740 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F02.l).lo) := by simp only [QI.smul, if_pos he739]
      have he741 : (1 : Int) ≠ 0 := by decide +kernel
      have he742 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he743 : (1 : Int) ≠ 0 := by decide +kernel
      have he744 : (0 : Int) * (3497635494127) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he745 : N3.frac (0) 1 * N3.frac (3497635494127) 2199023255552 = N3.frac (0) 1 := N3.mul he741 he742 he743 he744
      have he746 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)).lo = N3.frac (0) 1 := he740.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he734).trans he745)
      have he747 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F02.l).hi) := by simp only [QI.smul, if_pos he739]
      have he748 : (1 : Int) ≠ 0 := by decide +kernel
      have he749 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he750 : (1 : Int) ≠ 0 := by decide +kernel
      have he751 : (0 : Int) * (1748817747085) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he752 : N3.frac (0) 1 * N3.frac (1748817747085) 1099511627776 = N3.frac (0) 1 := N3.mul he748 he749 he750 he751
      have he753 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)).hi = N3.frac (0) 1 := he747.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he735).trans he752)
      have he754 : (q11EdgeEndpoint0082F02.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he755 : (q11EdgeEndpoint0082F02.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F02, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he756 : (0 : Int) < 200 := by decide +kernel
      have he757 : (0 : Int) < 1 := by decide +kernel
      have he758 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he759 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he757 he756 he758)
      have he760 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F02.a).lo) := by simp only [QI.smul, if_pos he759]
      have he761 : (200 : Int) ≠ 0 := by decide +kernel
      have he762 : (1 : Int) ≠ 0 := by decide +kernel
      have he763 : (1 : Int) ≠ 0 := by decide +kernel
      have he764 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he765 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he761 he762 he763 he764
      have he766 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)).lo = N3.frac (0) 1 := he760.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he754).trans he765)
      have he767 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F02.a).hi) := by simp only [QI.smul, if_pos he759]
      have he768 : (200 : Int) ≠ 0 := by decide +kernel
      have he769 : (1 : Int) ≠ 0 := by decide +kernel
      have he770 : (1 : Int) ≠ 0 := by decide +kernel
      have he771 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he772 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he768 he769 he770 he771
      have he773 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)).hi = N3.frac (0) 1 := he767.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he755).trans he772)
      have he774 : (1 : Int) ≠ 0 := by decide +kernel
      have he775 : (1 : Int) ≠ 0 := by decide +kernel
      have he776 : (1 : Int) ≠ 0 := by decide +kernel
      have he777 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he778 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he774 he775 he776 he777
      have he779 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he746 he766).trans he778
      have he780 : (1 : Int) ≠ 0 := by decide +kernel
      have he781 : (1 : Int) ≠ 0 := by decide +kernel
      have he782 : (1 : Int) ≠ 0 := by decide +kernel
      have he783 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he784 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he780 he781 he782 he783
      have he785 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he753 he773).trans he784
      have he786 : (q11EdgeEndpoint0082F03.l).lo = N3.frac (1952772792739) 1099511627776 := by simp only [q11EdgeEndpoint0082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he787 : (q11EdgeEndpoint0082F03.l).hi = N3.frac (488193198185) 274877906944 := by simp only [q11EdgeEndpoint0082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he788 : (0 : Int) < 1 := by decide +kernel
      have he789 : (0 : Int) < 1 := by decide +kernel
      have he790 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he791 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he789 he788 he790)
      have he792 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F03.l).lo) := by simp only [QI.smul, if_pos he791]
      have he793 : (1 : Int) ≠ 0 := by decide +kernel
      have he794 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have he795 : (1 : Int) ≠ 0 := by decide +kernel
      have he796 : (0 : Int) * (1952772792739) * 1 = (0 : Int) * 1 * (1099511627776) := by decide +kernel
      have he797 : N3.frac (0) 1 * N3.frac (1952772792739) 1099511627776 = N3.frac (0) 1 := N3.mul he793 he794 he795 he796
      have he798 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)).lo = N3.frac (0) 1 := he792.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he786).trans he797)
      have he799 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F03.l).hi) := by simp only [QI.smul, if_pos he791]
      have he800 : (1 : Int) ≠ 0 := by decide +kernel
      have he801 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he802 : (1 : Int) ≠ 0 := by decide +kernel
      have he803 : (0 : Int) * (488193198185) * 1 = (0 : Int) * 1 * (274877906944) := by decide +kernel
      have he804 : N3.frac (0) 1 * N3.frac (488193198185) 274877906944 = N3.frac (0) 1 := N3.mul he800 he801 he802 he803
      have he805 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)).hi = N3.frac (0) 1 := he799.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he787).trans he804)
      have he806 : (q11EdgeEndpoint0082F03.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he807 : (q11EdgeEndpoint0082F03.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F03, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he808 : (0 : Int) < 200 := by decide +kernel
      have he809 : (0 : Int) < 1 := by decide +kernel
      have he810 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he811 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he809 he808 he810)
      have he812 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F03.a).lo) := by simp only [QI.smul, if_pos he811]
      have he813 : (200 : Int) ≠ 0 := by decide +kernel
      have he814 : (1 : Int) ≠ 0 := by decide +kernel
      have he815 : (1 : Int) ≠ 0 := by decide +kernel
      have he816 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he817 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he813 he814 he815 he816
      have he818 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)).lo = N3.frac (0) 1 := he812.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he806).trans he817)
      have he819 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F03.a).hi) := by simp only [QI.smul, if_pos he811]
      have he820 : (200 : Int) ≠ 0 := by decide +kernel
      have he821 : (1 : Int) ≠ 0 := by decide +kernel
      have he822 : (1 : Int) ≠ 0 := by decide +kernel
      have he823 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he824 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he820 he821 he822 he823
      have he825 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)).hi = N3.frac (0) 1 := he819.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he807).trans he824)
      have he826 : (1 : Int) ≠ 0 := by decide +kernel
      have he827 : (1 : Int) ≠ 0 := by decide +kernel
      have he828 : (1 : Int) ≠ 0 := by decide +kernel
      have he829 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he830 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he826 he827 he828 he829
      have he831 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he798 he818).trans he830
      have he832 : (1 : Int) ≠ 0 := by decide +kernel
      have he833 : (1 : Int) ≠ 0 := by decide +kernel
      have he834 : (1 : Int) ≠ 0 := by decide +kernel
      have he835 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he836 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he832 he833 he834 he835
      have he837 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he805 he825).trans he836
      have he838 : (q11EdgeEndpoint0082F04.l).lo = N3.frac (1062374807769) 549755813888 := by simp only [q11EdgeEndpoint0082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he839 : (q11EdgeEndpoint0082F04.l).hi = N3.frac (1062374807785) 549755813888 := by simp only [q11EdgeEndpoint0082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he840 : (0 : Int) < 1 := by decide +kernel
      have he841 : (0 : Int) < 1 := by decide +kernel
      have he842 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he843 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he841 he840 he842)
      have he844 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F04.l).lo) := by simp only [QI.smul, if_pos he843]
      have he845 : (1 : Int) ≠ 0 := by decide +kernel
      have he846 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he847 : (1 : Int) ≠ 0 := by decide +kernel
      have he848 : (0 : Int) * (1062374807769) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he849 : N3.frac (0) 1 * N3.frac (1062374807769) 549755813888 = N3.frac (0) 1 := N3.mul he845 he846 he847 he848
      have he850 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)).lo = N3.frac (0) 1 := he844.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he838).trans he849)
      have he851 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082F04.l).hi) := by simp only [QI.smul, if_pos he843]
      have he852 : (1 : Int) ≠ 0 := by decide +kernel
      have he853 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have he854 : (1 : Int) ≠ 0 := by decide +kernel
      have he855 : (0 : Int) * (1062374807785) * 1 = (0 : Int) * 1 * (549755813888) := by decide +kernel
      have he856 : N3.frac (0) 1 * N3.frac (1062374807785) 549755813888 = N3.frac (0) 1 := N3.mul he852 he853 he854 he855
      have he857 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)).hi = N3.frac (0) 1 := he851.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he839).trans he856)
      have he858 : (q11EdgeEndpoint0082F04.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he859 : (q11EdgeEndpoint0082F04.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082F04, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he860 : (0 : Int) < 200 := by decide +kernel
      have he861 : (0 : Int) < 1 := by decide +kernel
      have he862 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he863 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he861 he860 he862)
      have he864 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F04.a).lo) := by simp only [QI.smul, if_pos he863]
      have he865 : (200 : Int) ≠ 0 := by decide +kernel
      have he866 : (1 : Int) ≠ 0 := by decide +kernel
      have he867 : (1 : Int) ≠ 0 := by decide +kernel
      have he868 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he869 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he865 he866 he867 he868
      have he870 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a)).lo = N3.frac (0) 1 := he864.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he858).trans he869)
      have he871 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082F04.a).hi) := by simp only [QI.smul, if_pos he863]
      have he872 : (200 : Int) ≠ 0 := by decide +kernel
      have he873 : (1 : Int) ≠ 0 := by decide +kernel
      have he874 : (1 : Int) ≠ 0 := by decide +kernel
      have he875 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he876 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he872 he873 he874 he875
      have he877 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a)).hi = N3.frac (0) 1 := he871.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he859).trans he876)
      have he878 : (1 : Int) ≠ 0 := by decide +kernel
      have he879 : (1 : Int) ≠ 0 := by decide +kernel
      have he880 : (1 : Int) ≠ 0 := by decide +kernel
      have he881 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he882 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he878 he879 he880 he881
      have he883 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he850 he870).trans he882
      have he884 : (1 : Int) ≠ 0 := by decide +kernel
      have he885 : (1 : Int) ≠ 0 := by decide +kernel
      have he886 : (1 : Int) ≠ 0 := by decide +kernel
      have he887 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he888 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he884 he885 he886 he887
      have he889 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he857 he877).trans he888
      have he890 : (q11EdgeEndpoint0082E0.l).lo = N3.frac (1931032369991) 2199023255552 := by simp only [q11EdgeEndpoint0082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he891 : (q11EdgeEndpoint0082E0.l).hi = N3.frac (241379046275) 274877906944 := by simp only [q11EdgeEndpoint0082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he892 : (0 : Int) < 1 := by decide +kernel
      have he893 : (0 : Int) < 1 := by decide +kernel
      have he894 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he895 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he893 he892 he894)
      have he896 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082E0.l).lo) := by simp only [QI.smul, if_pos he895]
      have he897 : (1 : Int) ≠ 0 := by decide +kernel
      have he898 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he899 : (1 : Int) ≠ 0 := by decide +kernel
      have he900 : (0 : Int) * (1931032369991) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he901 : N3.frac (0) 1 * N3.frac (1931032369991) 2199023255552 = N3.frac (0) 1 := N3.mul he897 he898 he899 he900
      have he902 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)).lo = N3.frac (0) 1 := he896.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he890).trans he901)
      have he903 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082E0.l).hi) := by simp only [QI.smul, if_pos he895]
      have he904 : (1 : Int) ≠ 0 := by decide +kernel
      have he905 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have he906 : (1 : Int) ≠ 0 := by decide +kernel
      have he907 : (0 : Int) * (241379046275) * 1 = (0 : Int) * 1 * (274877906944) := by decide +kernel
      have he908 : N3.frac (0) 1 * N3.frac (241379046275) 274877906944 = N3.frac (0) 1 := N3.mul he904 he905 he906 he907
      have he909 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)).hi = N3.frac (0) 1 := he903.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he891).trans he908)
      have he910 : (q11EdgeEndpoint0082E0.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he911 : (q11EdgeEndpoint0082E0.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082E0, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he912 : (0 : Int) < 200 := by decide +kernel
      have he913 : (0 : Int) < 1 := by decide +kernel
      have he914 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he915 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he913 he912 he914)
      have he916 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082E0.a).lo) := by simp only [QI.smul, if_pos he915]
      have he917 : (200 : Int) ≠ 0 := by decide +kernel
      have he918 : (1 : Int) ≠ 0 := by decide +kernel
      have he919 : (1 : Int) ≠ 0 := by decide +kernel
      have he920 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he921 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he917 he918 he919 he920
      have he922 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a)).lo = N3.frac (0) 1 := he916.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he910).trans he921)
      have he923 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082E0.a).hi) := by simp only [QI.smul, if_pos he915]
      have he924 : (200 : Int) ≠ 0 := by decide +kernel
      have he925 : (1 : Int) ≠ 0 := by decide +kernel
      have he926 : (1 : Int) ≠ 0 := by decide +kernel
      have he927 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he928 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he924 he925 he926 he927
      have he929 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a)).hi = N3.frac (0) 1 := he923.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he911).trans he928)
      have he930 : (1 : Int) ≠ 0 := by decide +kernel
      have he931 : (1 : Int) ≠ 0 := by decide +kernel
      have he932 : (1 : Int) ≠ 0 := by decide +kernel
      have he933 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he934 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he930 he931 he932 he933
      have he935 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he902 he922).trans he934
      have he936 : (1 : Int) ≠ 0 := by decide +kernel
      have he937 : (1 : Int) ≠ 0 := by decide +kernel
      have he938 : (1 : Int) ≠ 0 := by decide +kernel
      have he939 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he940 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he936 he937 he938 he939
      have he941 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he909 he929).trans he940
      have he942 : (q11EdgeEndpoint0082E2.l).lo = N3.frac (-1980038764317) 2199023255552 := by simp only [q11EdgeEndpoint0082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he943 : (q11EdgeEndpoint0082E2.l).hi = N3.frac (-1980038764285) 2199023255552 := by simp only [q11EdgeEndpoint0082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he944 : (0 : Int) < 1 := by decide +kernel
      have he945 : (0 : Int) < 1 := by decide +kernel
      have he946 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he947 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he945 he944 he946)
      have he948 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082E2.l).lo) := by simp only [QI.smul, if_pos he947]
      have he949 : (1 : Int) ≠ 0 := by decide +kernel
      have he950 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he951 : (1 : Int) ≠ 0 := by decide +kernel
      have he952 : (0 : Int) * (-1980038764317) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he953 : N3.frac (0) 1 * N3.frac (-1980038764317) 2199023255552 = N3.frac (0) 1 := N3.mul he949 he950 he951 he952
      have he954 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)).lo = N3.frac (0) 1 := he948.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he942).trans he953)
      have he955 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeEndpoint0082E2.l).hi) := by simp only [QI.smul, if_pos he947]
      have he956 : (1 : Int) ≠ 0 := by decide +kernel
      have he957 : (2199023255552 : Int) ≠ 0 := by decide +kernel
      have he958 : (1 : Int) ≠ 0 := by decide +kernel
      have he959 : (0 : Int) * (-1980038764285) * 1 = (0 : Int) * 1 * (2199023255552) := by decide +kernel
      have he960 : N3.frac (0) 1 * N3.frac (-1980038764285) 2199023255552 = N3.frac (0) 1 := N3.mul he956 he957 he958 he959
      have he961 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)).hi = N3.frac (0) 1 := he955.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he943).trans he960)
      have he962 : (q11EdgeEndpoint0082E2.a).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he963 : (q11EdgeEndpoint0082E2.a).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082E2, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he964 : (0 : Int) < 200 := by decide +kernel
      have he965 : (0 : Int) < 1 := by decide +kernel
      have he966 : (0 : Int) * 200 ≤ (229 : Int) * 1 := by decide +kernel
      have he967 : (0 : Rat) ≤ q11EdgeEndpoint0082Yp := by rw [he159] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he965 he964 he966)
      have he968 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a)).lo = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082E2.a).lo) := by simp only [QI.smul, if_pos he967]
      have he969 : (200 : Int) ≠ 0 := by decide +kernel
      have he970 : (1 : Int) ≠ 0 := by decide +kernel
      have he971 : (1 : Int) ≠ 0 := by decide +kernel
      have he972 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he973 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he969 he970 he971 he972
      have he974 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a)).lo = N3.frac (0) 1 := he968.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he962).trans he973)
      have he975 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a)).hi = (q11EdgeEndpoint0082Yp) * ((q11EdgeEndpoint0082E2.a).hi) := by simp only [QI.smul, if_pos he967]
      have he976 : (200 : Int) ≠ 0 := by decide +kernel
      have he977 : (1 : Int) ≠ 0 := by decide +kernel
      have he978 : (1 : Int) ≠ 0 := by decide +kernel
      have he979 : (229 : Int) * (0) * 1 = (0 : Int) * 200 * (1) := by decide +kernel
      have he980 : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he976 he977 he978 he979
      have he981 : (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a)).hi = N3.frac (0) 1 := he975.trans ((congrArg₂ (fun x y : Rat => x * y) he159 he963).trans he980)
      have he982 : (1 : Int) ≠ 0 := by decide +kernel
      have he983 : (1 : Int) ≠ 0 := by decide +kernel
      have he984 : (1 : Int) ≠ 0 := by decide +kernel
      have he985 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he986 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he982 he983 he984 he985
      have he987 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he954 he974).trans he986
      have he988 : (1 : Int) ≠ 0 := by decide +kernel
      have he989 : (1 : Int) ≠ 0 := by decide +kernel
      have he990 : (1 : Int) ≠ 0 := by decide +kernel
      have he991 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he992 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he988 he989 he990 he991
      have he993 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he961 he981).trans he992
      have he994 : (0 : Int) < 1 := by decide +kernel
      have he995 : (0 : Int) < 1 := by decide +kernel
      have he996 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he997 : (0 : Rat) ≤ q11EdgeEndpoint0082Xp := by rw [he158] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he995 he994 he996)
      have he998 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)).lo = (q11EdgeEndpoint0082Xp) * ((q11EdgeGlobals082L11).lo) := by simp only [QI.smul, if_pos he997]
      have he999 : (1 : Int) ≠ 0 := by decide +kernel
      have he1000 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he1001 : (1 : Int) ≠ 0 := by decide +kernel
      have he1002 : (0 : Int) * (1257187716482548928405104471) * 1 = (0 : Int) * 1 * (524288000000000000000000000) := by decide +kernel
      have he1003 : N3.frac (0) 1 * N3.frac (1257187716482548928405104471) 524288000000000000000000000 = N3.frac (0) 1 := N3.mul he999 he1000 he1001 he1002
      have he1004 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)).lo = N3.frac (0) 1 := he998.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he151).trans he1003)
      have he1005 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)).hi = (q11EdgeEndpoint0082Xp) * ((q11EdgeGlobals082L11).hi) := by simp only [QI.smul, if_pos he997]
      have he1006 : (1 : Int) ≠ 0 := by decide +kernel
      have he1007 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have he1008 : (1 : Int) ≠ 0 := by decide +kernel
      have he1009 : (0 : Int) * (157148464642155793327314923) * 1 = (0 : Int) * 1 * (65536000000000000000000000) := by decide +kernel
      have he1010 : N3.frac (0) 1 * N3.frac (157148464642155793327314923) 65536000000000000000000000 = N3.frac (0) 1 := N3.mul he1006 he1007 he1008 he1009
      have he1011 : (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)).hi = N3.frac (0) 1 := he1005.trans ((congrArg₂ (fun x y : Rat => x * y) he158 he152).trans he1010)
      have he1012 : (1 : Int) ≠ 0 := by decide +kernel
      have he1013 : (1 : Int) ≠ 0 := by decide +kernel
      have he1014 : (1 : Int) ≠ 0 := by decide +kernel
      have he1015 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1016 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1012 he1013 he1014 he1015
      have he1017 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he207 he265).trans he1016
      have he1018 : (1 : Int) ≠ 0 := by decide +kernel
      have he1019 : (1 : Int) ≠ 0 := by decide +kernel
      have he1020 : (1 : Int) ≠ 0 := by decide +kernel
      have he1021 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1022 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1018 he1019 he1020 he1021
      have he1023 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he213 he259).trans he1022
      have he1024 : (0 : Int) < 93750000000 := by decide +kernel
      have he1025 : (0 : Int) < 1 := by decide +kernel
      have he1026 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
      have he1027 : (0 : Rat) ≤ q11RhoPQ 0 := by rw [he19] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1025 he1024 he1026)
      have he1028 : (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))))).lo = (q11RhoPQ 0) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))).lo) := by simp only [QI.smul, if_pos he1027]
      have he1029 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1030 : (1 : Int) ≠ 0 := by decide +kernel
      have he1031 : (1 : Int) ≠ 0 := by decide +kernel
      have he1032 : (7 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1033 : N3.frac (7) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1029 he1030 he1031 he1032
      have he1034 : (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))))).lo = N3.frac (0) 1 := he1028.trans ((congrArg₂ (fun x y : Rat => x * y) he19 he1017).trans he1033)
      have he1035 : (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))))).hi = (q11RhoPQ 0) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))).hi) := by simp only [QI.smul, if_pos he1027]
      have he1036 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1037 : (1 : Int) ≠ 0 := by decide +kernel
      have he1038 : (1 : Int) ≠ 0 := by decide +kernel
      have he1039 : (7 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1040 : N3.frac (7) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1036 he1037 he1038 he1039
      have he1041 : (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))))).hi = N3.frac (0) 1 := he1035.trans ((congrArg₂ (fun x y : Rat => x * y) he19 he1023).trans he1040)
      have he1042 : (1 : Int) ≠ 0 := by decide +kernel
      have he1043 : (1 : Int) ≠ 0 := by decide +kernel
      have he1044 : (1 : Int) ≠ 0 := by decide +kernel
      have he1045 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1046 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1042 he1043 he1044 he1045
      have he1047 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he2 he1034).trans he1046
      have he1048 : (1 : Int) ≠ 0 := by decide +kernel
      have he1049 : (1 : Int) ≠ 0 := by decide +kernel
      have he1050 : (1 : Int) ≠ 0 := by decide +kernel
      have he1051 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1052 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1048 he1049 he1050 he1051
      have he1053 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he3 he1041).trans he1052
      have he1054 : (1 : Int) ≠ 0 := by decide +kernel
      have he1055 : (1 : Int) ≠ 0 := by decide +kernel
      have he1056 : (1 : Int) ≠ 0 := by decide +kernel
      have he1057 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1058 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1054 he1055 he1056 he1057
      have he1059 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he259 he317).trans he1058
      have he1060 : (1 : Int) ≠ 0 := by decide +kernel
      have he1061 : (1 : Int) ≠ 0 := by decide +kernel
      have he1062 : (1 : Int) ≠ 0 := by decide +kernel
      have he1063 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1064 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1060 he1061 he1062 he1063
      have he1065 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he265 he311).trans he1064
      have he1066 : (0 : Int) < 1 := by decide +kernel
      have he1067 : (0 : Int) < 1 := by decide +kernel
      have he1068 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he1069 : (0 : Rat) ≤ q11RhoPQ 1 := by rw [he32] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1067 he1066 he1068)
      have he1070 : (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))))).lo = (q11RhoPQ 1) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))).lo) := by simp only [QI.smul, if_pos he1069]
      have he1071 : (1 : Int) ≠ 0 := by decide +kernel
      have he1072 : (1 : Int) ≠ 0 := by decide +kernel
      have he1073 : (1 : Int) ≠ 0 := by decide +kernel
      have he1074 : (0 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1075 : N3.frac (0) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1071 he1072 he1073 he1074
      have he1076 : (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))))).lo = N3.frac (0) 1 := he1070.trans ((congrArg₂ (fun x y : Rat => x * y) he32 he1059).trans he1075)
      have he1077 : (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))))).hi = (q11RhoPQ 1) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))).hi) := by simp only [QI.smul, if_pos he1069]
      have he1078 : (1 : Int) ≠ 0 := by decide +kernel
      have he1079 : (1 : Int) ≠ 0 := by decide +kernel
      have he1080 : (1 : Int) ≠ 0 := by decide +kernel
      have he1081 : (0 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1082 : N3.frac (0) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1078 he1079 he1080 he1081
      have he1083 : (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))))).hi = N3.frac (0) 1 := he1077.trans ((congrArg₂ (fun x y : Rat => x * y) he32 he1065).trans he1082)
      have he1084 : (1 : Int) ≠ 0 := by decide +kernel
      have he1085 : (1 : Int) ≠ 0 := by decide +kernel
      have he1086 : (1 : Int) ≠ 0 := by decide +kernel
      have he1087 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1088 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1084 he1085 he1086 he1087
      have he1089 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1047 he1076).trans he1088
      have he1090 : (1 : Int) ≠ 0 := by decide +kernel
      have he1091 : (1 : Int) ≠ 0 := by decide +kernel
      have he1092 : (1 : Int) ≠ 0 := by decide +kernel
      have he1093 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1094 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1090 he1091 he1092 he1093
      have he1095 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1053 he1083).trans he1094
      have he1096 : (1 : Int) ≠ 0 := by decide +kernel
      have he1097 : (1 : Int) ≠ 0 := by decide +kernel
      have he1098 : (1 : Int) ≠ 0 := by decide +kernel
      have he1099 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1100 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1096 he1097 he1098 he1099
      have he1101 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he311 he369).trans he1100
      have he1102 : (1 : Int) ≠ 0 := by decide +kernel
      have he1103 : (1 : Int) ≠ 0 := by decide +kernel
      have he1104 : (1 : Int) ≠ 0 := by decide +kernel
      have he1105 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1106 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1102 he1103 he1104 he1105
      have he1107 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he317 he363).trans he1106
      have he1108 : (0 : Int) < 15000000000 := by decide +kernel
      have he1109 : (0 : Int) < 1 := by decide +kernel
      have he1110 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
      have he1111 : (0 : Rat) ≤ q11RhoPQ 2 := by rw [he45] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1109 he1108 he1110)
      have he1112 : (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))))).lo = (q11RhoPQ 2) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))).lo) := by simp only [QI.smul, if_pos he1111]
      have he1113 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he1114 : (1 : Int) ≠ 0 := by decide +kernel
      have he1115 : (1 : Int) ≠ 0 := by decide +kernel
      have he1116 : (4308106253 : Int) * (0) * 1 = (0 : Int) * 15000000000 * (1) := by decide +kernel
      have he1117 : N3.frac (4308106253) 15000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1113 he1114 he1115 he1116
      have he1118 : (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))))).lo = N3.frac (0) 1 := he1112.trans ((congrArg₂ (fun x y : Rat => x * y) he45 he1101).trans he1117)
      have he1119 : (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))))).hi = (q11RhoPQ 2) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))).hi) := by simp only [QI.smul, if_pos he1111]
      have he1120 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have he1121 : (1 : Int) ≠ 0 := by decide +kernel
      have he1122 : (1 : Int) ≠ 0 := by decide +kernel
      have he1123 : (4308106253 : Int) * (0) * 1 = (0 : Int) * 15000000000 * (1) := by decide +kernel
      have he1124 : N3.frac (4308106253) 15000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1120 he1121 he1122 he1123
      have he1125 : (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))))).hi = N3.frac (0) 1 := he1119.trans ((congrArg₂ (fun x y : Rat => x * y) he45 he1107).trans he1124)
      have he1126 : (1 : Int) ≠ 0 := by decide +kernel
      have he1127 : (1 : Int) ≠ 0 := by decide +kernel
      have he1128 : (1 : Int) ≠ 0 := by decide +kernel
      have he1129 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1130 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1126 he1127 he1128 he1129
      have he1131 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1089 he1118).trans he1130
      have he1132 : (1 : Int) ≠ 0 := by decide +kernel
      have he1133 : (1 : Int) ≠ 0 := by decide +kernel
      have he1134 : (1 : Int) ≠ 0 := by decide +kernel
      have he1135 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1136 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1132 he1133 he1134 he1135
      have he1137 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1095 he1125).trans he1136
      have he1138 : (1 : Int) ≠ 0 := by decide +kernel
      have he1139 : (1 : Int) ≠ 0 := by decide +kernel
      have he1140 : (1 : Int) ≠ 0 := by decide +kernel
      have he1141 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1142 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1138 he1139 he1140 he1141
      have he1143 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he363 he421).trans he1142
      have he1144 : (1 : Int) ≠ 0 := by decide +kernel
      have he1145 : (1 : Int) ≠ 0 := by decide +kernel
      have he1146 : (1 : Int) ≠ 0 := by decide +kernel
      have he1147 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1148 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1144 he1145 he1146 he1147
      have he1149 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he369 he415).trans he1148
      have he1150 : (0 : Int) < 375000000000 := by decide +kernel
      have he1151 : (0 : Int) < 1 := by decide +kernel
      have he1152 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
      have he1153 : (0 : Rat) ≤ q11RhoPQ 3 := by rw [he54] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1151 he1150 he1152)
      have he1154 : (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))))).lo = (q11RhoPQ 3) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))).lo) := by simp only [QI.smul, if_pos he1153]
      have he1155 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he1156 : (1 : Int) ≠ 0 := by decide +kernel
      have he1157 : (1 : Int) ≠ 0 := by decide +kernel
      have he1158 : (206939134529 : Int) * (0) * 1 = (0 : Int) * 375000000000 * (1) := by decide +kernel
      have he1159 : N3.frac (206939134529) 375000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1155 he1156 he1157 he1158
      have he1160 : (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))))).lo = N3.frac (0) 1 := he1154.trans ((congrArg₂ (fun x y : Rat => x * y) he54 he1143).trans he1159)
      have he1161 : (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))))).hi = (q11RhoPQ 3) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))).hi) := by simp only [QI.smul, if_pos he1153]
      have he1162 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have he1163 : (1 : Int) ≠ 0 := by decide +kernel
      have he1164 : (1 : Int) ≠ 0 := by decide +kernel
      have he1165 : (206939134529 : Int) * (0) * 1 = (0 : Int) * 375000000000 * (1) := by decide +kernel
      have he1166 : N3.frac (206939134529) 375000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1162 he1163 he1164 he1165
      have he1167 : (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))))).hi = N3.frac (0) 1 := he1161.trans ((congrArg₂ (fun x y : Rat => x * y) he54 he1149).trans he1166)
      have he1168 : (1 : Int) ≠ 0 := by decide +kernel
      have he1169 : (1 : Int) ≠ 0 := by decide +kernel
      have he1170 : (1 : Int) ≠ 0 := by decide +kernel
      have he1171 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1172 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1168 he1169 he1170 he1171
      have he1173 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1131 he1160).trans he1172
      have he1174 : (1 : Int) ≠ 0 := by decide +kernel
      have he1175 : (1 : Int) ≠ 0 := by decide +kernel
      have he1176 : (1 : Int) ≠ 0 := by decide +kernel
      have he1177 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1178 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1174 he1175 he1176 he1177
      have he1179 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1137 he1167).trans he1178
      have he1180 : (1 : Int) ≠ 0 := by decide +kernel
      have he1181 : (1 : Int) ≠ 0 := by decide +kernel
      have he1182 : (1 : Int) ≠ 0 := by decide +kernel
      have he1183 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1184 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1180 he1181 he1182 he1183
      have he1185 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he415 he473).trans he1184
      have he1186 : (1 : Int) ≠ 0 := by decide +kernel
      have he1187 : (1 : Int) ≠ 0 := by decide +kernel
      have he1188 : (1 : Int) ≠ 0 := by decide +kernel
      have he1189 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1190 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1186 he1187 he1188 he1189
      have he1191 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he421 he467).trans he1190
      have he1192 : (0 : Int) < 7500000000 := by decide +kernel
      have he1193 : (0 : Int) < 1 := by decide +kernel
      have he1194 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
      have he1195 : (0 : Rat) ≤ q11RhoPQ 4 := by rw [he67] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1193 he1192 he1194)
      have he1196 : (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))))).lo = (q11RhoPQ 4) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))).lo) := by simp only [QI.smul, if_pos he1195]
      have he1197 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he1198 : (1 : Int) ≠ 0 := by decide +kernel
      have he1199 : (1 : Int) ≠ 0 := by decide +kernel
      have he1200 : (5217083837 : Int) * (0) * 1 = (0 : Int) * 7500000000 * (1) := by decide +kernel
      have he1201 : N3.frac (5217083837) 7500000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1197 he1198 he1199 he1200
      have he1202 : (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))))).lo = N3.frac (0) 1 := he1196.trans ((congrArg₂ (fun x y : Rat => x * y) he67 he1185).trans he1201)
      have he1203 : (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))))).hi = (q11RhoPQ 4) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))).hi) := by simp only [QI.smul, if_pos he1195]
      have he1204 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have he1205 : (1 : Int) ≠ 0 := by decide +kernel
      have he1206 : (1 : Int) ≠ 0 := by decide +kernel
      have he1207 : (5217083837 : Int) * (0) * 1 = (0 : Int) * 7500000000 * (1) := by decide +kernel
      have he1208 : N3.frac (5217083837) 7500000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1204 he1205 he1206 he1207
      have he1209 : (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))))).hi = N3.frac (0) 1 := he1203.trans ((congrArg₂ (fun x y : Rat => x * y) he67 he1191).trans he1208)
      have he1210 : (1 : Int) ≠ 0 := by decide +kernel
      have he1211 : (1 : Int) ≠ 0 := by decide +kernel
      have he1212 : (1 : Int) ≠ 0 := by decide +kernel
      have he1213 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1214 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1210 he1211 he1212 he1213
      have he1215 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1173 he1202).trans he1214
      have he1216 : (1 : Int) ≠ 0 := by decide +kernel
      have he1217 : (1 : Int) ≠ 0 := by decide +kernel
      have he1218 : (1 : Int) ≠ 0 := by decide +kernel
      have he1219 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1220 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1216 he1217 he1218 he1219
      have he1221 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1179 he1209).trans he1220
      have he1222 : (1 : Int) ≠ 0 := by decide +kernel
      have he1223 : (1 : Int) ≠ 0 := by decide +kernel
      have he1224 : (1 : Int) ≠ 0 := by decide +kernel
      have he1225 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1226 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1222 he1223 he1224 he1225
      have he1227 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he467 he525).trans he1226
      have he1228 : (1 : Int) ≠ 0 := by decide +kernel
      have he1229 : (1 : Int) ≠ 0 := by decide +kernel
      have he1230 : (1 : Int) ≠ 0 := by decide +kernel
      have he1231 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1232 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1228 he1229 he1230 he1231
      have he1233 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he473 he519).trans he1232
      have he1234 : (0 : Int) < 93750000000 := by decide +kernel
      have he1235 : (0 : Int) < 1 := by decide +kernel
      have he1236 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
      have he1237 : (0 : Rat) ≤ q11RhoPQ 5 := by rw [he80] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1235 he1234 he1236)
      have he1238 : (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))))).lo = (q11RhoPQ 5) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))).lo) := by simp only [QI.smul, if_pos he1237]
      have he1239 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1240 : (1 : Int) ≠ 0 := by decide +kernel
      have he1241 : (1 : Int) ≠ 0 := by decide +kernel
      have he1242 : (80414701531 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1243 : N3.frac (80414701531) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1239 he1240 he1241 he1242
      have he1244 : (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))))).lo = N3.frac (0) 1 := he1238.trans ((congrArg₂ (fun x y : Rat => x * y) he80 he1227).trans he1243)
      have he1245 : (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))))).hi = (q11RhoPQ 5) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))).hi) := by simp only [QI.smul, if_pos he1237]
      have he1246 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1247 : (1 : Int) ≠ 0 := by decide +kernel
      have he1248 : (1 : Int) ≠ 0 := by decide +kernel
      have he1249 : (80414701531 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1250 : N3.frac (80414701531) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1246 he1247 he1248 he1249
      have he1251 : (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))))).hi = N3.frac (0) 1 := he1245.trans ((congrArg₂ (fun x y : Rat => x * y) he80 he1233).trans he1250)
      have he1252 : (1 : Int) ≠ 0 := by decide +kernel
      have he1253 : (1 : Int) ≠ 0 := by decide +kernel
      have he1254 : (1 : Int) ≠ 0 := by decide +kernel
      have he1255 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1256 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1252 he1253 he1254 he1255
      have he1257 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1215 he1244).trans he1256
      have he1258 : (1 : Int) ≠ 0 := by decide +kernel
      have he1259 : (1 : Int) ≠ 0 := by decide +kernel
      have he1260 : (1 : Int) ≠ 0 := by decide +kernel
      have he1261 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1262 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1258 he1259 he1260 he1261
      have he1263 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1221 he1251).trans he1262
      have he1264 : (1 : Int) ≠ 0 := by decide +kernel
      have he1265 : (1 : Int) ≠ 0 := by decide +kernel
      have he1266 : (1 : Int) ≠ 0 := by decide +kernel
      have he1267 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1268 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1264 he1265 he1266 he1267
      have he1269 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he519 he577).trans he1268
      have he1270 : (1 : Int) ≠ 0 := by decide +kernel
      have he1271 : (1 : Int) ≠ 0 := by decide +kernel
      have he1272 : (1 : Int) ≠ 0 := by decide +kernel
      have he1273 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1274 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1270 he1271 he1272 he1273
      have he1275 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he525 he571).trans he1274
      have he1276 : (0 : Int) < 93750000000 := by decide +kernel
      have he1277 : (0 : Int) < 1 := by decide +kernel
      have he1278 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
      have he1279 : (0 : Rat) ≤ q11RhoPQ 6 := by rw [he93] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1277 he1276 he1278)
      have he1280 : (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))))).lo = (q11RhoPQ 6) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))).lo) := by simp only [QI.smul, if_pos he1279]
      have he1281 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1282 : (1 : Int) ≠ 0 := by decide +kernel
      have he1283 : (1 : Int) ≠ 0 := by decide +kernel
      have he1284 : (93749999999 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1285 : N3.frac (93749999999) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1281 he1282 he1283 he1284
      have he1286 : (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))))).lo = N3.frac (0) 1 := he1280.trans ((congrArg₂ (fun x y : Rat => x * y) he93 he1269).trans he1285)
      have he1287 : (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))))).hi = (q11RhoPQ 6) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))).hi) := by simp only [QI.smul, if_pos he1279]
      have he1288 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1289 : (1 : Int) ≠ 0 := by decide +kernel
      have he1290 : (1 : Int) ≠ 0 := by decide +kernel
      have he1291 : (93749999999 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1292 : N3.frac (93749999999) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1288 he1289 he1290 he1291
      have he1293 : (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))))).hi = N3.frac (0) 1 := he1287.trans ((congrArg₂ (fun x y : Rat => x * y) he93 he1275).trans he1292)
      have he1294 : (1 : Int) ≠ 0 := by decide +kernel
      have he1295 : (1 : Int) ≠ 0 := by decide +kernel
      have he1296 : (1 : Int) ≠ 0 := by decide +kernel
      have he1297 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1298 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1294 he1295 he1296 he1297
      have he1299 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1257 he1286).trans he1298
      have he1300 : (1 : Int) ≠ 0 := by decide +kernel
      have he1301 : (1 : Int) ≠ 0 := by decide +kernel
      have he1302 : (1 : Int) ≠ 0 := by decide +kernel
      have he1303 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1304 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1300 he1301 he1302 he1303
      have he1305 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1263 he1293).trans he1304
      have he1306 : (1 : Int) ≠ 0 := by decide +kernel
      have he1307 : (1 : Int) ≠ 0 := by decide +kernel
      have he1308 : (1 : Int) ≠ 0 := by decide +kernel
      have he1309 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1310 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1306 he1307 he1308 he1309
      have he1311 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he571 he629).trans he1310
      have he1312 : (1 : Int) ≠ 0 := by decide +kernel
      have he1313 : (1 : Int) ≠ 0 := by decide +kernel
      have he1314 : (1 : Int) ≠ 0 := by decide +kernel
      have he1315 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1316 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1312 he1313 he1314 he1315
      have he1317 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he577 he623).trans he1316
      have he1318 : (0 : Int) < 93750000000 := by decide +kernel
      have he1319 : (0 : Int) < 1 := by decide +kernel
      have he1320 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
      have he1321 : (0 : Rat) ≤ q11RhoPQ 7 := by rw [he98] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1319 he1318 he1320)
      have he1322 : (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))))).lo = (q11RhoPQ 7) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))).lo) := by simp only [QI.smul, if_pos he1321]
      have he1323 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1324 : (1 : Int) ≠ 0 := by decide +kernel
      have he1325 : (1 : Int) ≠ 0 := by decide +kernel
      have he1326 : (93749999999 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1327 : N3.frac (93749999999) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1323 he1324 he1325 he1326
      have he1328 : (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))))).lo = N3.frac (0) 1 := he1322.trans ((congrArg₂ (fun x y : Rat => x * y) he98 he1311).trans he1327)
      have he1329 : (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))))).hi = (q11RhoPQ 7) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))).hi) := by simp only [QI.smul, if_pos he1321]
      have he1330 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have he1331 : (1 : Int) ≠ 0 := by decide +kernel
      have he1332 : (1 : Int) ≠ 0 := by decide +kernel
      have he1333 : (93749999999 : Int) * (0) * 1 = (0 : Int) * 93750000000 * (1) := by decide +kernel
      have he1334 : N3.frac (93749999999) 93750000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1330 he1331 he1332 he1333
      have he1335 : (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))))).hi = N3.frac (0) 1 := he1329.trans ((congrArg₂ (fun x y : Rat => x * y) he98 he1317).trans he1334)
      have he1336 : (1 : Int) ≠ 0 := by decide +kernel
      have he1337 : (1 : Int) ≠ 0 := by decide +kernel
      have he1338 : (1 : Int) ≠ 0 := by decide +kernel
      have he1339 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1340 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1336 he1337 he1338 he1339
      have he1341 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1299 he1328).trans he1340
      have he1342 : (1 : Int) ≠ 0 := by decide +kernel
      have he1343 : (1 : Int) ≠ 0 := by decide +kernel
      have he1344 : (1 : Int) ≠ 0 := by decide +kernel
      have he1345 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1346 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1342 he1343 he1344 he1345
      have he1347 : (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1305 he1335).trans he1346
      have he1348 : (1 : Int) ≠ 0 := by decide +kernel
      have he1349 : (1 : Int) ≠ 0 := by decide +kernel
      have he1350 : (1 : Int) ≠ 0 := by decide +kernel
      have he1351 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1352 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1348 he1349 he1350 he1351
      have he1353 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he727 he681).trans he1352
      have he1354 : (1 : Int) ≠ 0 := by decide +kernel
      have he1355 : (1 : Int) ≠ 0 := by decide +kernel
      have he1356 : (1 : Int) ≠ 0 := by decide +kernel
      have he1357 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1358 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1354 he1355 he1356 he1357
      have he1359 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he733 he675).trans he1358
      have he1360 : (0 : Int) < 187500000000 := by decide +kernel
      have he1361 : (0 : Int) < 1 := by decide +kernel
      have he1362 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
      have he1363 : (0 : Rat) ≤ q11RhoFQ 0 := by rw [he112] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1361 he1360 he1362)
      have he1364 : (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))))).lo = (q11RhoFQ 0) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))).lo) := by simp only [QI.smul, if_pos he1363]
      have he1365 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he1366 : (1 : Int) ≠ 0 := by decide +kernel
      have he1367 : (1 : Int) ≠ 0 := by decide +kernel
      have he1368 : (145909140791 : Int) * (0) * 1 = (0 : Int) * 187500000000 * (1) := by decide +kernel
      have he1369 : N3.frac (145909140791) 187500000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1365 he1366 he1367 he1368
      have he1370 : (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))))).lo = N3.frac (0) 1 := he1364.trans ((congrArg₂ (fun x y : Rat => x * y) he112 he1353).trans he1369)
      have he1371 : (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))))).hi = (q11RhoFQ 0) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))).hi) := by simp only [QI.smul, if_pos he1363]
      have he1372 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have he1373 : (1 : Int) ≠ 0 := by decide +kernel
      have he1374 : (1 : Int) ≠ 0 := by decide +kernel
      have he1375 : (145909140791 : Int) * (0) * 1 = (0 : Int) * 187500000000 * (1) := by decide +kernel
      have he1376 : N3.frac (145909140791) 187500000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1372 he1373 he1374 he1375
      have he1377 : (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))))).hi = N3.frac (0) 1 := he1371.trans ((congrArg₂ (fun x y : Rat => x * y) he112 he1359).trans he1376)
      have he1378 : (1 : Int) ≠ 0 := by decide +kernel
      have he1379 : (1 : Int) ≠ 0 := by decide +kernel
      have he1380 : (1 : Int) ≠ 0 := by decide +kernel
      have he1381 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1382 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1378 he1379 he1380 he1381
      have he1383 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he2 he1370).trans he1382
      have he1384 : (1 : Int) ≠ 0 := by decide +kernel
      have he1385 : (1 : Int) ≠ 0 := by decide +kernel
      have he1386 : (1 : Int) ≠ 0 := by decide +kernel
      have he1387 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1388 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1384 he1385 he1386 he1387
      have he1389 : (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he3 he1377).trans he1388
      have he1390 : (1 : Int) ≠ 0 := by decide +kernel
      have he1391 : (1 : Int) ≠ 0 := by decide +kernel
      have he1392 : (1 : Int) ≠ 0 := by decide +kernel
      have he1393 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1394 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1390 he1391 he1392 he1393
      have he1395 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he779 he733).trans he1394
      have he1396 : (1 : Int) ≠ 0 := by decide +kernel
      have he1397 : (1 : Int) ≠ 0 := by decide +kernel
      have he1398 : (1 : Int) ≠ 0 := by decide +kernel
      have he1399 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1400 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1396 he1397 he1398 he1399
      have he1401 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he785 he727).trans he1400
      have he1402 : (0 : Int) < 300000000000 := by decide +kernel
      have he1403 : (0 : Int) < 1 := by decide +kernel
      have he1404 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
      have he1405 : (0 : Rat) ≤ q11RhoFQ 1 := by rw [he125] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1403 he1402 he1404)
      have he1406 : (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))))).lo = (q11RhoFQ 1) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))).lo) := by simp only [QI.smul, if_pos he1405]
      have he1407 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he1408 : (1 : Int) ≠ 0 := by decide +kernel
      have he1409 : (1 : Int) ≠ 0 := by decide +kernel
      have he1410 : (65207867581 : Int) * (0) * 1 = (0 : Int) * 300000000000 * (1) := by decide +kernel
      have he1411 : N3.frac (65207867581) 300000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1407 he1408 he1409 he1410
      have he1412 : (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))))).lo = N3.frac (0) 1 := he1406.trans ((congrArg₂ (fun x y : Rat => x * y) he125 he1395).trans he1411)
      have he1413 : (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))))).hi = (q11RhoFQ 1) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))).hi) := by simp only [QI.smul, if_pos he1405]
      have he1414 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have he1415 : (1 : Int) ≠ 0 := by decide +kernel
      have he1416 : (1 : Int) ≠ 0 := by decide +kernel
      have he1417 : (65207867581 : Int) * (0) * 1 = (0 : Int) * 300000000000 * (1) := by decide +kernel
      have he1418 : N3.frac (65207867581) 300000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1414 he1415 he1416 he1417
      have he1419 : (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))))).hi = N3.frac (0) 1 := he1413.trans ((congrArg₂ (fun x y : Rat => x * y) he125 he1401).trans he1418)
      have he1420 : (1 : Int) ≠ 0 := by decide +kernel
      have he1421 : (1 : Int) ≠ 0 := by decide +kernel
      have he1422 : (1 : Int) ≠ 0 := by decide +kernel
      have he1423 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1424 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1420 he1421 he1422 he1423
      have he1425 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1383 he1412).trans he1424
      have he1426 : (1 : Int) ≠ 0 := by decide +kernel
      have he1427 : (1 : Int) ≠ 0 := by decide +kernel
      have he1428 : (1 : Int) ≠ 0 := by decide +kernel
      have he1429 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1430 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1426 he1427 he1428 he1429
      have he1431 : (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1389 he1419).trans he1430
      have he1432 : (1 : Int) ≠ 0 := by decide +kernel
      have he1433 : (1 : Int) ≠ 0 := by decide +kernel
      have he1434 : (1 : Int) ≠ 0 := by decide +kernel
      have he1435 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1436 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1432 he1433 he1434 he1435
      have he1437 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he831 he785).trans he1436
      have he1438 : (1 : Int) ≠ 0 := by decide +kernel
      have he1439 : (1 : Int) ≠ 0 := by decide +kernel
      have he1440 : (1 : Int) ≠ 0 := by decide +kernel
      have he1441 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1442 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1438 he1439 he1440 he1441
      have he1443 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he837 he779).trans he1442
      have he1444 : (0 : Int) < 500000000000 := by decide +kernel
      have he1445 : (0 : Int) < 1 := by decide +kernel
      have he1446 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
      have he1447 : (0 : Rat) ≤ q11RhoFQ 2 := by rw [he138] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1445 he1444 he1446)
      have he1448 : (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))))).lo = (q11RhoFQ 2) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))).lo) := by simp only [QI.smul, if_pos he1447]
      have he1449 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he1450 : (1 : Int) ≠ 0 := by decide +kernel
      have he1451 : (1 : Int) ≠ 0 := by decide +kernel
      have he1452 : (2229178589 : Int) * (0) * 1 = (0 : Int) * 500000000000 * (1) := by decide +kernel
      have he1453 : N3.frac (2229178589) 500000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1449 he1450 he1451 he1452
      have he1454 : (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))))).lo = N3.frac (0) 1 := he1448.trans ((congrArg₂ (fun x y : Rat => x * y) he138 he1437).trans he1453)
      have he1455 : (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))))).hi = (q11RhoFQ 2) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))).hi) := by simp only [QI.smul, if_pos he1447]
      have he1456 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have he1457 : (1 : Int) ≠ 0 := by decide +kernel
      have he1458 : (1 : Int) ≠ 0 := by decide +kernel
      have he1459 : (2229178589 : Int) * (0) * 1 = (0 : Int) * 500000000000 * (1) := by decide +kernel
      have he1460 : N3.frac (2229178589) 500000000000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1456 he1457 he1458 he1459
      have he1461 : (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))))).hi = N3.frac (0) 1 := he1455.trans ((congrArg₂ (fun x y : Rat => x * y) he138 he1443).trans he1460)
      have he1462 : (1 : Int) ≠ 0 := by decide +kernel
      have he1463 : (1 : Int) ≠ 0 := by decide +kernel
      have he1464 : (1 : Int) ≠ 0 := by decide +kernel
      have he1465 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1466 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1462 he1463 he1464 he1465
      have he1467 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1425 he1454).trans he1466
      have he1468 : (1 : Int) ≠ 0 := by decide +kernel
      have he1469 : (1 : Int) ≠ 0 := by decide +kernel
      have he1470 : (1 : Int) ≠ 0 := by decide +kernel
      have he1471 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1472 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1468 he1469 he1470 he1471
      have he1473 : (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1431 he1461).trans he1472
      have he1474 : (1 : Int) ≠ 0 := by decide +kernel
      have he1475 : (1 : Int) ≠ 0 := by decide +kernel
      have he1476 : (1 : Int) ≠ 0 := by decide +kernel
      have he1477 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1478 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1474 he1475 he1476 he1477
      have he1479 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he883 he837).trans he1478
      have he1480 : (1 : Int) ≠ 0 := by decide +kernel
      have he1481 : (1 : Int) ≠ 0 := by decide +kernel
      have he1482 : (1 : Int) ≠ 0 := by decide +kernel
      have he1483 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1484 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1480 he1481 he1482 he1483
      have he1485 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he889 he831).trans he1484
      have he1486 : (0 : Int) < 1 := by decide +kernel
      have he1487 : (0 : Int) < 1 := by decide +kernel
      have he1488 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
      have he1489 : (0 : Rat) ≤ q11RhoFQ 3 := by rw [he150] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1487 he1486 he1488)
      have he1490 : (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))).lo = (q11RhoFQ 3) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)))).lo) := by simp only [QI.smul, if_pos he1489]
      have he1491 : (1 : Int) ≠ 0 := by decide +kernel
      have he1492 : (1 : Int) ≠ 0 := by decide +kernel
      have he1493 : (1 : Int) ≠ 0 := by decide +kernel
      have he1494 : (0 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1495 : N3.frac (0) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1491 he1492 he1493 he1494
      have he1496 : (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))).lo = N3.frac (0) 1 := he1490.trans ((congrArg₂ (fun x y : Rat => x * y) he150 he1479).trans he1495)
      have he1497 : (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))).hi = (q11RhoFQ 3) * ((QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)))).hi) := by simp only [QI.smul, if_pos he1489]
      have he1498 : (1 : Int) ≠ 0 := by decide +kernel
      have he1499 : (1 : Int) ≠ 0 := by decide +kernel
      have he1500 : (1 : Int) ≠ 0 := by decide +kernel
      have he1501 : (0 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1502 : N3.frac (0) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1498 he1499 he1500 he1501
      have he1503 : (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))).hi = N3.frac (0) 1 := he1497.trans ((congrArg₂ (fun x y : Rat => x * y) he150 he1485).trans he1502)
      have he1504 : (1 : Int) ≠ 0 := by decide +kernel
      have he1505 : (1 : Int) ≠ 0 := by decide +kernel
      have he1506 : (1 : Int) ≠ 0 := by decide +kernel
      have he1507 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1508 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1504 he1505 he1506 he1507
      have he1509 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1467 he1496).trans he1508
      have he1510 : (1 : Int) ≠ 0 := by decide +kernel
      have he1511 : (1 : Int) ≠ 0 := by decide +kernel
      have he1512 : (1 : Int) ≠ 0 := by decide +kernel
      have he1513 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1514 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1510 he1511 he1512 he1513
      have he1515 : (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a)))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1473 he1503).trans he1514
      have he1516 : (1 : Int) ≠ 0 := by decide +kernel
      have he1517 : (1 : Int) ≠ 0 := by decide +kernel
      have he1518 : (1 : Int) ≠ 0 := by decide +kernel
      have he1519 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1520 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1516 he1517 he1518 he1519
      have he1521 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he207 he629).trans he1520
      have he1522 : (1 : Int) ≠ 0 := by decide +kernel
      have he1523 : (1 : Int) ≠ 0 := by decide +kernel
      have he1524 : (1 : Int) ≠ 0 := by decide +kernel
      have he1525 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1526 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1522 he1523 he1524 he1525
      have he1527 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he213 he623).trans he1526
      have he1528 : (1 : Int) ≠ 0 := by decide +kernel
      have he1529 : (1 : Int) ≠ 0 := by decide +kernel
      have he1530 : (1 : Int) ≠ 0 := by decide +kernel
      have he1531 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1532 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1528 he1529 he1530 he1531
      have he1533 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he935 he993).trans he1532
      have he1534 : (1 : Int) ≠ 0 := by decide +kernel
      have he1535 : (1 : Int) ≠ 0 := by decide +kernel
      have he1536 : (1 : Int) ≠ 0 := by decide +kernel
      have he1537 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1538 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1534 he1535 he1536 he1537
      have he1539 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he941 he987).trans he1538
      have he1540 : (1 : Int) ≠ 0 := by decide +kernel
      have he1541 : (1 : Int) ≠ 0 := by decide +kernel
      have he1542 : (1 : Int) ≠ 0 := by decide +kernel
      have he1543 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1544 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1540 he1541 he1542 he1543
      have he1545 : (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1521 he1533).trans he1544
      have he1546 : (1 : Int) ≠ 0 := by decide +kernel
      have he1547 : (1 : Int) ≠ 0 := by decide +kernel
      have he1548 : (1 : Int) ≠ 0 := by decide +kernel
      have he1549 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1550 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1546 he1547 he1548 he1549
      have he1551 : (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1527 he1539).trans he1550
      have he1552 : (1 : Int) ≠ 0 := by decide +kernel
      have he1553 : (1 : Int) ≠ 0 := by decide +kernel
      have he1554 : (1 : Int) ≠ 0 := by decide +kernel
      have he1555 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1556 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1552 he1553 he1554 he1555
      have he1557 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he675 he941).trans he1556
      have he1558 : (1 : Int) ≠ 0 := by decide +kernel
      have he1559 : (1 : Int) ≠ 0 := by decide +kernel
      have he1560 : (1 : Int) ≠ 0 := by decide +kernel
      have he1561 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1562 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1558 he1559 he1560 he1561
      have he1563 : (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he681 he935).trans he1562
      have he1564 : (1 : Int) ≠ 0 := by decide +kernel
      have he1565 : (1 : Int) ≠ 0 := by decide +kernel
      have he1566 : (1 : Int) ≠ 0 := by decide +kernel
      have he1567 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1568 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1564 he1565 he1566 he1567
      have he1569 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1004 he1557).trans he1568
      have he1570 : (1 : Int) ≠ 0 := by decide +kernel
      have he1571 : (1 : Int) ≠ 0 := by decide +kernel
      have he1572 : (1 : Int) ≠ 0 := by decide +kernel
      have he1573 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1574 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1570 he1571 he1572 he1573
      have he1575 : (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1011 he1563).trans he1574
      have he1576 : (1 : Int) ≠ 0 := by decide +kernel
      have he1577 : (1 : Int) ≠ 0 := by decide +kernel
      have he1578 : (1 : Int) ≠ 0 := by decide +kernel
      have he1579 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1580 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1576 he1577 he1578 he1579
      have he1581 : (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat)))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1569 he2).trans he1580
      have he1582 : (1 : Int) ≠ 0 := by decide +kernel
      have he1583 : (1 : Int) ≠ 0 := by decide +kernel
      have he1584 : (1 : Int) ≠ 0 := by decide +kernel
      have he1585 : ((0 : Int) * 1 + (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1586 : N3.frac (0) 1 + N3.frac (0) 1 = N3.frac (0) 1 := N3.add he1582 he1583 he1584 he1585
      have he1587 : (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat)))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x + y) he1575 he3).trans he1586
      have he1588 : (1 : Int) ≠ 0 := by decide +kernel
      have he1589 : (1 : Int) ≠ 0 := by decide +kernel
      have he1590 : (1 : Int) ≠ 0 := by decide +kernel
      have he1591 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1592 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1588 he1589 he1590 he1591
      have he1593 : (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1545 he1587).trans he1592
      have he1594 : (1 : Int) ≠ 0 := by decide +kernel
      have he1595 : (1 : Int) ≠ 0 := by decide +kernel
      have he1596 : (1 : Int) ≠ 0 := by decide +kernel
      have he1597 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1598 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1594 he1595 he1596 he1597
      have he1599 : (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1551 he1581).trans he1598
      have he1600 : (0 : Int) < 1 := by decide +kernel
      have he1601 : (0 : Int) < 1 := by decide +kernel
      have he1602 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have he1603 : (0 : Rat) ≤ (2 : Rat) := by rw [he5] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1601 he1600 he1602)
      have he1604 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))))))).lo = ((2 : Rat)) * ((QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))).lo) := by simp only [QI.smul, if_pos he1603]
      have he1605 : (1 : Int) ≠ 0 := by decide +kernel
      have he1606 : (1 : Int) ≠ 0 := by decide +kernel
      have he1607 : (1 : Int) ≠ 0 := by decide +kernel
      have he1608 : (2 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1609 : N3.frac (2) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1605 he1606 he1607 he1608
      have he1610 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))))))).lo = N3.frac (0) 1 := he1604.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he1341).trans he1609)
      have he1611 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))))))).hi = ((2 : Rat)) * ((QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))).hi) := by simp only [QI.smul, if_pos he1603]
      have he1612 : (1 : Int) ≠ 0 := by decide +kernel
      have he1613 : (1 : Int) ≠ 0 := by decide +kernel
      have he1614 : (1 : Int) ≠ 0 := by decide +kernel
      have he1615 : (2 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1616 : N3.frac (2) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1612 he1613 he1614 he1615
      have he1617 : (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a))))))).hi = N3.frac (0) 1 := he1611.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he1347).trans he1616)
      have he1618 : (1 : Int) ≠ 0 := by decide +kernel
      have he1619 : (1 : Int) ≠ 0 := by decide +kernel
      have he1620 : (1 : Int) ≠ 0 := by decide +kernel
      have he1621 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1622 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1618 he1619 he1620 he1621
      have he1623 : (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1593 he1617).trans he1622
      have he1624 : (1 : Int) ≠ 0 := by decide +kernel
      have he1625 : (1 : Int) ≠ 0 := by decide +kernel
      have he1626 : (1 : Int) ≠ 0 := by decide +kernel
      have he1627 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1628 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1624 he1625 he1626 he1627
      have he1629 : (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1599 he1610).trans he1628
      have he1630 : (1 : Int) ≠ 0 := by decide +kernel
      have he1631 : (1 : Int) ≠ 0 := by decide +kernel
      have he1632 : (1 : Int) ≠ 0 := by decide +kernel
      have he1633 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1634 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1630 he1631 he1632 he1633
      have he1635 : (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1623 he1515).trans he1634
      have he1636 : (1 : Int) ≠ 0 := by decide +kernel
      have he1637 : (1 : Int) ≠ 0 := by decide +kernel
      have he1638 : (1 : Int) ≠ 0 := by decide +kernel
      have he1639 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1640 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1636 he1637 he1638 he1639
      have he1641 : (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1629 he1509).trans he1640
      have he1642 : (0 : Int) < 1 := by decide +kernel
      have he1643 : (0 : Int) < 1 := by decide +kernel
      have he1644 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have he1645 : (0 : Rat) ≤ (2 : Rat) := by rw [he5] <;> simpa only [N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, zero_div, div_one] using (N3.le he1643 he1642 he1644)
      have he1646 : (QI.smul ((2 : Rat)) (q11LiteralEndpoint0082FS48.d)).lo = ((2 : Rat)) * ((q11LiteralEndpoint0082FS48.d).lo) := by simp only [QI.smul, if_pos he1645]
      have he1647 : (1 : Int) ≠ 0 := by decide +kernel
      have he1648 : (1 : Int) ≠ 0 := by decide +kernel
      have he1649 : (1 : Int) ≠ 0 := by decide +kernel
      have he1650 : (2 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1651 : N3.frac (2) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1647 he1648 he1649 he1650
      have he1652 : (QI.smul ((2 : Rat)) (q11LiteralEndpoint0082FS48.d)).lo = N3.frac (0) 1 := he1646.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he160).trans he1651)
      have he1653 : (QI.smul ((2 : Rat)) (q11LiteralEndpoint0082FS48.d)).hi = ((2 : Rat)) * ((q11LiteralEndpoint0082FS48.d).hi) := by simp only [QI.smul, if_pos he1645]
      have he1654 : (1 : Int) ≠ 0 := by decide +kernel
      have he1655 : (1 : Int) ≠ 0 := by decide +kernel
      have he1656 : (1 : Int) ≠ 0 := by decide +kernel
      have he1657 : (2 : Int) * (0) * 1 = (0 : Int) * 1 * (1) := by decide +kernel
      have he1658 : N3.frac (2) 1 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul he1654 he1655 he1656 he1657
      have he1659 : (QI.smul ((2 : Rat)) (q11LiteralEndpoint0082FS48.d)).hi = N3.frac (0) 1 := he1653.trans ((congrArg₂ (fun x y : Rat => x * y) he5 he161).trans he1658)
      have he1660 : (1 : Int) ≠ 0 := by decide +kernel
      have he1661 : (1 : Int) ≠ 0 := by decide +kernel
      have he1662 : (1 : Int) ≠ 0 := by decide +kernel
      have he1663 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1664 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1660 he1661 he1662 he1663
      have he1665 : (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))))) (QI.smul ((2 : Rat)) (q11LiteralEndpoint0082FS48.d))).lo = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1635 he1659).trans he1664
      have he1666 : (1 : Int) ≠ 0 := by decide +kernel
      have he1667 : (1 : Int) ≠ 0 := by decide +kernel
      have he1668 : (1 : Int) ≠ 0 := by decide +kernel
      have he1669 : ((0 : Int) * 1 - (0 : Int) * 1) * 1 = (0 : Int) * 1 * 1 := by decide +kernel
      have he1670 : N3.frac (0) 1 - N3.frac (0) 1 = N3.frac (0) 1 := N3.sub he1666 he1667 he1668 he1669
      have he1671 : (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))))) (QI.smul ((2 : Rat)) (q11LiteralEndpoint0082FS48.d))).hi = N3.frac (0) 1 := (congrArg₂ (fun x y : Rat => x - y) he1641 he1652).trans he1670
      have he1672 : (q11EdgeEndpoint0082D).lo = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082D, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      have he1673 : (q11EdgeEndpoint0082D).hi = N3.frac (0) 1 := by simp only [q11EdgeEndpoint0082D, N3.frac, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
      unfold q11QIFields082
      constructor
      · change (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))))) (QI.smul ((2 : Rat)) (q11LiteralEndpoint0082FS48.d))).lo = (q11EdgeEndpoint0082D).lo
        exact he1665.trans he1672.symm
      · change (QI.sub (QI.sub (QI.sub (QI.sub (QI.add (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E2.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E2.a))))) (QI.add (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeGlobals082L11)) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082E0.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082E0.a))))) (QI.pt ((0 : Rat))))) (QI.smul ((2 : Rat)) (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoPQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P00.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a)))))) (QI.smul (q11RhoPQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a)))))) (QI.smul (q11RhoPQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a)))))) (QI.smul (q11RhoPQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a)))))) (QI.smul (q11RhoPQ 4) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a)))))) (QI.smul (q11RhoPQ 5) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P05.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P05.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a)))))) (QI.smul (q11RhoPQ 6) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P06.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P06.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a)))))) (QI.smul (q11RhoPQ 7) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P07.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P07.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082P08.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082P08.a)))))))) (QI.add (QI.add (QI.add (QI.add (QI.pt ((0 : Rat))) (QI.smul (q11RhoFQ 0) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F00.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F00.a)))))) (QI.smul (q11RhoFQ 1) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F01.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F01.a)))))) (QI.smul (q11RhoFQ 2) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F02.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F02.a)))))) (QI.smul (q11RhoFQ 3) (QI.sub (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F04.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F04.a))) (QI.add (QI.smul (q11EdgeEndpoint0082Xp) (q11EdgeEndpoint0082F03.l)) (QI.smul (q11EdgeEndpoint0082Yp) (q11EdgeEndpoint0082F03.a))))))) (QI.smul ((2 : Rat)) (q11LiteralEndpoint0082FS48.d))).hi = (q11EdgeEndpoint0082D).hi
        exact he1671.trans he1673.symm)
theorem q11EdgeEndpoint0082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) = q11EdgeEndpoint0082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) (1 : Rat) (0 : Rat) q11EdgeEndpoint0082X q11EdgeEndpoint0082Y q11EdgeEndpoint0082PE q11EdgeEndpoint0082FE q11EdgeEndpoint0082E0 q11EdgeEndpoint0082E2 q11LiteralEndpoint0082FS48 q11EdgeEndpoint0082W
    q11EdgeEndpoint0082X_exact q11EdgeEndpoint0082Y_exact q11EdgeEndpoint0082PE_exact q11EdgeEndpoint0082FE_exact q11EdgeEndpoint0082E0_exact q11EdgeEndpoint0082E2_exact q11LiteralEndpoint0082FS48_exact q11EdgeEndpoint0082WCore_exact

end Li2Lean.P0.Q11Data
end
