/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.NatCheck.FixedEdge

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

open TickInterval

def massDen : Nat := 1000000000000

structure Coordinates where
  x : Z
  y : Z
  xp : Z
  yp : Z
  den : Nat
  step : Nat

def Coordinates.ofCircle (c s : Z) (d : Nat) : Coordinates :=
  ⟨((Z.nat (Nat.mul 11281 d)).add (c.mulNat 12783)).mulNat 32,
   s.mulNat 366400, (s.mulNat 409056).neg, c.mulNat 366400, Nat.mul 320000 d, Nat.mul 10000 d⟩

def Coordinates.pinned (q : Coordinates) (i : Nat) : Z :=
  q.x.sub (Z.nat (Nat.mul (Nat.add 8 i) q.step))

def Coordinates.frequency (q : Coordinates) (i : Nat) : Z :=
  q.x.add (Z.nat (Nat.mul (Nat.add 16 i) q.step))

def Coordinates.minusTwo (q : Coordinates) : Z :=
  q.x.sub (Z.nat (Nat.mul 2 q.den))

structure SegmentWitness where
  first : ReductionWitness
  rest : List ReductionWitness

def directedDiff (pinned : Bool) (prev next : TickInterval) : TickInterval :=
  cond pinned (prev.sub next) (next.sub prev)

def directedDiffQ (pinned : Bool) (prev next : QI) : QI :=
  cond pinned (QI.sub prev next) (QI.sub next prev)

structure EdgeWalk where
  ok : Bool
  index : Nat
  last : EdgeTicks
  w : TickInterval
  d : TickInterval

/-- The trailing edge of a cell is carried into the next cell. -/
def edgeWalk (q : Coordinates) (point : Nat → Z) (pinned : Bool) (s : EdgeWalk) :
    List Nat → List ReductionWitness → EdgeWalk
  | [], [] => s
  | m :: ms, w :: ws =>
    let j := Nat.succ s.index
    let p := point j
    let e := edgeTicks p q.y q.den w
    let mh := Z.nat (Nat.mul 32 m)
    let a := directedDiff pinned s.last.g e.g
    let b := directedDiff pinned (edgeDerivativeTicks q.xp q.yp s.last)
      (edgeDerivativeTicks q.xp q.yp e)
    let next := ⟨s.ok && edgeOK p q.y q.den w, j, e, s.w.add (a.smul mh), s.d.add (b.smul mh)⟩
    edgeWalk q point pinned next ms ws
  | _, _ => {s with ok := false}

def startWalk (q : Coordinates) (point : Nat → Z) (w : ReductionWitness) : EdgeWalk :=
  let p := point 0
  ⟨edgeOK p q.y q.den w, 0, edgeTicks p q.y q.den w, zero, zero⟩

def runWalk (q : Coordinates) (point : Nat → Z) (pinned : Bool)
    (masses : List Nat) (w : SegmentWitness) : EdgeTicks × EdgeWalk :=
  let s := startWalk q point w.first
  (s.last, edgeWalk q point pinned s masses w.rest)

private theorem directedDiff_val (pinned : Bool) (x y : TickInterval) (d : Nat) :
    (directedDiff pinned x y).decode d = directedDiffQ pinned (x.decode d) (y.decode d) := by
  cases pinned <;> simp only [directedDiff, directedDiffQ, Bool.cond_true, Bool.cond_false, sub_val]

def Coordinates.realEdge (q : Coordinates) (u : Z) : EV :=
  edge ((u.val : ℚ) / q.den) ((q.y.val : ℚ) / q.den)

def Coordinates.realDeriv (q : Coordinates) (e : EV) : QI :=
  QI.add (QI.smul ((q.xp.val : ℚ) / q.den) e.l) (QI.smul ((q.yp.val : ℚ) / q.den) e.a)

theorem Coordinates.edge_val (q : Coordinates) (u : Z) (w : ReductionWitness)
    (h : edgeOK u q.y q.den w = true) :
    (edgeTicks u q.y q.den w).decode = q.realEdge u :=
  edgeTicks_val _ _ _ _ h

def massTerm (pinned : Bool) (m : Nat → Nat) (e : Nat → QI) (j : Nat) : QI :=
  QI.smul (32 * (m j : ℚ) / massDen) (directedDiffQ pinned (e j) (e (j + 1)))

private theorem massWeight_val (x : TickInterval) (d m : Nat) :
    (x.smul (Z.nat (Nat.mul 32 m))).decode (Nat.mul massDen d) =
      QI.smul (32 * (m : ℚ) / massDen) (x.decode d) := by
  rw [smul_val _ _ _ _ (by decide)]
  congr 1
  change ((↑(32 * m : Nat) : ℚ) / massDen) = _
  rw [Nat.cast_mul, Nat.cast_ofNat]

private theorem walk_back (q : Coordinates) (point : Nat → Z) (pinned : Bool)
    (l : List Nat) (ks : List ReductionWitness) (r : EdgeWalk) :
    (edgeWalk q point pinned r l ks).ok = true → r.ok = true := by
  induction l generalizing ks r with
  | nil => cases ks <;> simp [edgeWalk]
  | cons m ms i =>
    cases ks with
    | nil => simp [edgeWalk]
    | cons k ks =>
      intro h
      have hh := i _ _ h
      exact (andTrue.mp hh).1

private theorem walk_spec (q : Coordinates) (point : Nat → Z) (pinned : Bool)
    (hq : 0 < q.den) (masses : Nat → Nat) (rows : List Nat) (ws : List ReductionWitness)
    (s : EdgeWalk) (hLast : s.last.decode = q.realEdge (point s.index))
    (hW : s.w.decode (Nat.mul massDen grid) =
      QI.sumIdx s.index (massTerm pinned masses (fun j => (q.realEdge (point j)).g)))
    (hD : s.d.decode (Nat.mul massDen (Nat.mul q.den twiceGrid)) =
      QI.sumIdx s.index (massTerm pinned masses (fun j => q.realDeriv (q.realEdge (point j)))))
    (hm : ∀ j < rows.length, rows.getD j 0 = masses (s.index + j)) :
    let t := edgeWalk q point pinned s rows ws
    t.ok = true →
      s.ok = true ∧ t.index = s.index + rows.length ∧ t.last.decode = q.realEdge (point t.index) ∧
      t.w.decode (Nat.mul massDen grid) =
        QI.sumIdx t.index (massTerm pinned masses (fun j => (q.realEdge (point j)).g)) ∧
      t.d.decode (Nat.mul massDen (Nat.mul q.den twiceGrid)) =
        QI.sumIdx t.index (massTerm pinned masses (fun j => q.realDeriv (q.realEdge (point j)))) := by
  induction rows generalizing ws s with
  | nil =>
    cases ws with
    | nil =>
      dsimp only [edgeWalk, List.length_nil, Nat.add_zero]
      intro h
      exact ⟨h, rfl, hLast, hW, hD⟩
    | cons w ws => simp [edgeWalk]
  | cons m ms ih =>
    cases ws with
    | nil => simp [edgeWalk]
    | cons w ws =>
      let j := Nat.succ s.index
      let p := point j
      let e := edgeTicks p q.y q.den w
      let a := directedDiff pinned s.last.g e.g
      let b := directedDiff pinned (edgeDerivativeTicks q.xp q.yp s.last) (edgeDerivativeTicks q.xp q.yp e)
      let t : EdgeWalk := ⟨s.ok && edgeOK p q.y q.den w, j, e,
        s.w.add (a.smul (Z.nat (Nat.mul 32 m))), s.d.add (b.smul (Z.nat (Nat.mul 32 m)))⟩
      change let v := edgeWalk q point pinned t ms ws; v.ok = true → _
      dsimp only
      intro h
      have hi : t.index = s.index + 1 := rfl
      have hMass : m = masses s.index := by simpa using hm 0 (by simp)
      have hrest : ∀ k < ms.length, ms.getD k 0 = masses (t.index + k) := by
        intro k hk
        simpa [hi, Nat.add_assoc, Nat.add_comm 1 k] using hm (k + 1) (by simpa using hk)
      have hNext := andTrue.mp (walk_back q point pinned ms ws t h)
      have he : e.decode = q.realEdge p := q.edge_val p w hNext.2
      have hV : t.w.decode (Nat.mul massDen grid) =
          QI.sumIdx t.index (massTerm pinned masses (fun k => (q.realEdge (point k)).g)) := by
        change (s.w.add (a.smul (Z.nat (Nat.mul 32 m)))).decode (Nat.mul massDen grid) = _
        rw [hi, QI.sumIdx, add_val, massWeight_val, hW]
        congr 1
        dsimp only [a]
        rw [directedDiff_val]
        change QI.smul _ (directedDiffQ pinned s.last.decode.g e.decode.g) = _
        rw [hLast, he, hMass]
        rfl
      have hDv : t.d.decode (Nat.mul massDen (Nat.mul q.den twiceGrid)) =
          QI.sumIdx t.index (massTerm pinned masses (fun k => q.realDeriv (q.realEdge (point k)))) := by
        change (s.d.add (b.smul (Z.nat (Nat.mul 32 m)))).decode
          (Nat.mul massDen (Nat.mul q.den twiceGrid)) = _
        rw [hi, QI.sumIdx, add_val, massWeight_val, hD]
        congr 1
        dsimp only [b]
        rw [directedDiff_val, edgeDerivativeTicks_val _ _ q.den _ hq,
          edgeDerivativeTicks_val _ _ q.den _ hq, hLast, he, hMass]
        rfl
      have hh := ih ws t he hV hDv hrest h
      change s.ok = true ∧ (edgeWalk q point pinned t ms ws).index = s.index + (m :: ms).length ∧ _
      exact ⟨hNext.1, by simpa [hi, Nat.add_assoc, Nat.add_comm 1 ms.length] using hh.2.1, hh.2.2⟩

theorem runWalk_spec (q : Coordinates) (point : Nat → Z) (pinned : Bool)
    (hq : 0 < q.den) (masses : List Nat) (w : SegmentWitness)
    (h : (runWalk q point pinned masses w).2.ok = true) :
    let r := runWalk q point pinned masses w
    r.1.decode = q.realEdge (point 0) ∧ r.2.last.decode = q.realEdge (point masses.length) ∧
    r.2.w.decode (Nat.mul massDen grid) =
      QI.sumIdx masses.length (massTerm pinned (fun j => masses.getD j 0) (fun j => (q.realEdge (point j)).g)) ∧
    r.2.d.decode (Nat.mul massDen (Nat.mul q.den twiceGrid)) =
      QI.sumIdx masses.length (massTerm pinned (fun j => masses.getD j 0)
        (fun j => q.realDeriv (q.realEdge (point j)))) := by
  let s := startWalk q point w.first
  let t := edgeWalk q point pinned s masses w.rest
  have hs : s.ok = true := walk_back q point pinned masses w.rest s h
  have he : s.last.decode = q.realEdge (point 0) := q.edge_val _ _ hs
  have hwalk := walk_spec q point pinned hq (fun j => masses.getD j 0) masses w.rest s he
    (zero_val _) (zero_val _) (fun j _ => by simp [s, startWalk]) h
  obtain ⟨_, hi, hl, hw, hd⟩ := hwalk
  change t.index = 0 + masses.length at hi
  rw [Nat.zero_add] at hi
  change s.last.decode = _ ∧ t.last.decode = _ ∧ t.w.decode _ = _ ∧ t.d.decode _ = _
  exact ⟨he, hi ▸ hl, hi ▸ hw, hi ▸ hd⟩

end Li2Lean.P0.CA.Contour.NatCheck
end
