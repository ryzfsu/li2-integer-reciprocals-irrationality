module
public import Li2Lean.P0.CA.Frequency.NatCheck.ContourSound

@[expose] public section
set_option Elab.async false

namespace Li2Lean.P0.CA.Frequency.NatCheck

open Li2Lean.LogSegment Li2Lean.P0.ConfigContourReference

def Row.decode (row : Row) : RowI :=
  ((row.p : Int), row.q, (row.r : Int), row.h, ((row.n : Int) : Rat) / row.d)

def Beta.decode (beta : Beta) : Nat × Int := (beta.1, value beta.2)

def Beta.action (low high : Nat) (beta : Nat × Int) : Int :=
  if beta.1 = 0 then 0
  else if 0 ≤ beta.2 then fdiv (beta.2 * ((low ^ beta.1 : Nat) : Int)) (sNat ^ beta.1)
  else fdiv (beta.2 * ((high ^ beta.1 : Nat) : Int)) (sNat ^ beta.1)

theorem sigmaTerm_eq (beta : Beta) (low high : Nat) :
    value (sigmaTerm low high beta) = Beta.action low high beta.decode := by
  have hs : 0 < sigmaScale ^ beta.1 := Nat.pow_pos (by decide : 0 < sigmaScale)
  simp only [sigmaTerm, Beta.action, Beta.decode, beq_iff_eq, le_true, value_pos, Int.natCast_zero]
  by_cases hn : beta.1 = 0
  · simp [hn]
  · by_cases hc : 0 ≤ value beta.2
    · simp [hn, hc, value_floorDiv _ _ hs, value_scale, show sNat = sigmaScale by rfl]
    · simp [hn, hc, value_floorDiv _ _ hs, value_scale, show sNat = sigmaScale by rfl]

theorem foldr_range (f : Nat → Int) (n : Nat) :
    (List.range n).foldr (fun i acc => f i + acc) 0 = sumToI f n := by
  have append (items : List Nat) (x : Int) :
      items.foldr (fun i acc => f i + acc) x =
        items.foldr (fun i acc => f i + acc) 0 + x := by
    induction items with
    | nil => simp
    | cons i items ih => simp only [List.foldr_cons, ih, Int.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, append, ih]
    simp [sumToI]

def Beta.matches (table : Pages Beta) : Prop :=
  table.flatten.map Beta.decode = (List.range 49).map (fun i => (i, betaM.getD i 0))

theorem sigmaTotal_eq (table : Pages Beta) (h : Beta.matches table) (low high : Nat) :
    value (table.sum (sigmaTerm low high)) = sumToI (sigM low high) 49 := by
  rw [value_sum, ← foldr_range]
  simp only [sigmaTerm_eq]
  change table.flatten.map Beta.decode = _ at h
  have e := congrArg (List.foldr (fun (b : Nat × Int) (acc : Int) =>
    Beta.action low high b + acc) 0) h
  simpa only [List.foldr_map, Function.comp_def, Beta.action, sigM] using e

def rowTermsFor (row : Row) : Int :=
  termsLowM (row.p : Int) row.q (row.r : Int) row.h freqTermsI

theorem checkRow_sound (beta : Pages Beta) (hb : Beta.matches beta) (row : Row) (total : Signed)
    (p q : Nat) (ht : value total = rowTermsFor row)
    (h : checkRow beta row total p q = true) :
    row.p = p ∧ row.q = q ∧ 0 < row.q ∧ 0 < row.h ∧ row.q ≤ 2 * row.p ∧
      row.decode.2.2.2.2 ≤ rowLowerI (row.p : Int) row.q (row.r : Int) row.h := by
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hqpos⟩, hhpos⟩, hdomain⟩, hdpos⟩, hdisc⟩,
    hslo⟩, hshi⟩, hrlo⟩, hrhi⟩, hcmp⟩ := h
  refine ⟨hp, hq, hqpos, hhpos, hdomain, ?_⟩
  obtain ⟨hrl, hrh⟩ := radius_eq row hhpos hdisc hslo hshi
  have hrd : 0 < radiusDen row := by unfold radiusDen centerDen sigmaScale; positivity
  obtain ⟨hsl, hsh⟩ := sigma_eq row hrlo hrhi hrd hrl hrh
  have hlog := congrArg Prod.snd (logMant_fraction _ _ _ hrhi hrd hrh)
  simp only [rowCompare, le_true, value_pos, value_scale, value_add, value_neg,
    value_log_high, sigmaTotal_eq beta hb, ht] at hcmp
  unfold rowTermsFor at hcmp
  rw [← hlog, ← hsl, ← hsh] at hcmp
  have hcmpQ := (Int.cast_le (R := Rat)).mpr hcmp
  simp only [Row.decode, rowLowerI, nuHiF, massQ, l2lo, l2hi, Int.cast_mul,
    Int.cast_add, Int.cast_neg, Int.cast_natCast] at hcmpQ ⊢
  have hqQ : (0 : Rat) < row.q := by positivity
  have hdQ : (0 : Rat) < row.d := by positivity
  have hE : (0 : Rat) < twoE := by exact_mod_cast twoE_pos
  have hM : (0 : Rat) < 1000000000000 := by norm_num
  apply (div_le_iff₀ hdQ).2
  apply (mul_le_mul_iff_right₀ (show (0 : Rat) < 2 * 1000000000000 * row.q * twoE by positivity)).mp
  unfold endpoint at hcmpQ
  convert hcmpQ using 1 <;> push_cast <;> field_simp <;> ring

theorem checkRows_endpoints (beta : Pages Beta) (rows : List Row) (totals : List Signed)
    (p q : Nat) (h : checkRows beta rows totals p q = true) :
    ∀ row ∈ rows, row.validEndpoints := by
  induction rows generalizing totals p q with
  | nil => simp
  | cons row rows ih =>
    cases totals with
    | nil => simp [checkRows] at h
    | cons total rest =>
      simp only [checkRows, Bool.and_eq_true] at h
      have head := h.1
      simp only [checkRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at head
      intro r hr
      rcases List.mem_cons.mp hr with rfl | mem
      · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hq⟩, hh⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := head
        exact ⟨hq, hh⟩
      · exact ih rest row.r row.h h.2 r mem

theorem checkRows_sound (beta : Pages Beta) (hb : Beta.matches beta) (rows : List Row)
    (totals : List Signed) (p q : Nat) (h : checkRows beta rows totals p q = true)
    (ht : totals.map value = rows.map rowTermsFor) :
    chainCheck (rows.map Row.decode) (p : Int) q (endVals (p : Int) q) = true := by
  induction rows generalizing totals p q with
  | nil => rfl
  | cons row rows ih =>
    cases totals with
    | nil => simp [checkRows] at h
    | cons total rest =>
      simp only [checkRows, Bool.and_eq_true] at h
      simp only [List.map_cons, List.cons.injEq] at ht
      obtain ⟨rfl, rfl, hq, hh, hdom, hlow⟩ := checkRow_sound beta hb row total p q ht.1 h.1
      simp only [List.map_cons, chainCheck, Row.decode, Bool.and_eq_true, decide_eq_true_eq,
        rowLowerV_eq]
      exact ⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, hq⟩, hh⟩, by exact_mod_cast hdom⟩, hlow⟩,
        ih rest row.r row.h h.2 ht.2⟩

/-- Interpret one checked block in the original reflected chain. -/
theorem sound (terms : Pages Term) (beta : Pages Beta) (rows : List Row) (p q : Nat)
    (hmap : terms.flatten.map Term.toTermI = freqTermsI)
    (hvalid : ∀ term ∈ terms.flatten, term.valid)
    (hb : Beta.matches beta) (h : check terms beta rows p q = true) :
    chainCheck (rows.map Row.decode) (p : Int) q (endVals (p : Int) q) = true := by
  simp only [check, Bool.and_eq_true] at h
  have hr := checkRows_endpoints _ _ _ _ _ h.2
  have ht := totals_eq terms rows p q hvalid hr
  have hm : rowTerms terms.flatten = rowTermsFor := by
    funext row
    unfold rowTerms rowTermsFor
    rw [hmap]
  rw [hm] at ht
  exact checkRows_sound beta hb rows _ p q h.2 ht

end Li2Lean.P0.CA.Frequency.NatCheck
end
