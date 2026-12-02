module
public import Li2Lean.P0.CA.Frequency.FixArith

@[expose] public section
set_option Elab.async false
namespace Li2Lean.P0.CA.Frequency.NatCheck.LogTable

/-- Entry i is floor(log2 i), with entry zero filled by zero.
The sentinel 1 in the low nibble is masked out for positive indices. -/
def byteTable : Nat := 83892346293574742360700908903487820902172259017307640060934037873608582042567116128597289417123516809856053143939983566907435225446727757163328800965087923815771154935430753157339369266858435423787050671480110843887040736975547339776974858844945086521096993316770532889331306718860913312289209500953177362689

def byteExponent (n : Nat) : Nat :=
  Nat.land (Nat.shiftRight byteTable (Nat.mul 4 (Nat.land n 255))) 15

def exponent (q : Nat) : Nat :=
  let k := cond (Nat.ble 4294967296 q) 32 0
  let q := Nat.shiftRight q k
  let j := cond (Nat.ble 65536 q) 16 0
  let q := Nat.shiftRight q j
  let i := cond (Nat.ble 256 q) 8 0
  Nat.add k (Nat.add j (Nat.add i (byteExponent (Nat.shiftRight q i))))

/-- The range test certifies the lookup result against the original bounded loop. -/
theorem loop_window (steps a b : Nat) (lo : b * 2 ^ steps ≤ a)
    (hi : a < 2 * (b * 2 ^ steps)) (fuel k : Nat) (hf : steps ≤ fuel) :
    dblLoop fuel a b k = (b * 2 ^ steps, k + steps) := by
  induction steps generalizing b fuel k with
  | zero =>
    simp only [pow_zero, Nat.mul_one, Nat.add_zero] at hi ⊢
    cases fuel with
    | zero => rfl
    | succ fuel => simp [dblLoop, Nat.not_le.mpr hi]
  | succ steps ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have m : b * 2 ^ (steps + 1) = (2*b) * 2 ^ steps := by rw [pow_succ]; ac_rfl
      rw [m] at lo hi ⊢
      have hpos : 0 < (2 : Nat) ^ steps := pow_pos (by decide) _
      have hle : 2*b ≤ a := (Nat.le_mul_of_pos_right _ hpos).trans lo
      rw [dblLoop, if_pos hle]
      simpa only [Nat.add_assoc, Nat.add_comm 1 steps] using
        ih (b := 2*b) lo hi (fuel := fuel) (k := k+1) (by omega)

/-- The five original odd Taylor terms, with the constant denominators specialized. -/
def loSeries (z : Nat) : Nat := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.div (Nat.pow z 1) (Nat.mul 1 (Nat.pow 2 0)))) (Nat.div (Nat.pow z 3) (Nat.mul 3 (Nat.pow 2 120)))) (Nat.div (Nat.pow z 5) (Nat.mul 5 (Nat.pow 2 240)))) (Nat.div (Nat.pow z 7) (Nat.mul 7 (Nat.pow 2 360)))) (Nat.div (Nat.pow z 9) (Nat.mul 9 (Nat.pow 2 480)))
def hiSeries (z : Nat) : Nat := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.div (Nat.sub (Nat.add (Nat.pow z 1) (Nat.mul 1 (Nat.pow 2 0))) 1) (Nat.mul 1 (Nat.pow 2 0)))) (Nat.div (Nat.sub (Nat.add (Nat.pow z 3) (Nat.mul 3 (Nat.pow 2 120))) 1) (Nat.mul 3 (Nat.pow 2 120)))) (Nat.div (Nat.sub (Nat.add (Nat.pow z 5) (Nat.mul 5 (Nat.pow 2 240))) 1) (Nat.mul 5 (Nat.pow 2 240)))) (Nat.div (Nat.sub (Nat.add (Nat.pow z 7) (Nat.mul 7 (Nat.pow 2 360))) 1) (Nat.mul 7 (Nat.pow 2 360)))) (Nat.div (Nat.sub (Nat.add (Nat.pow z 9) (Nat.mul 9 (Nat.pow 2 480))) 1) (Nat.mul 9 (Nat.pow 2 480)))

def ceilN (x d : Nat) : Nat := Nat.div (Nat.sub (Nat.add x d) 1) d

def core (a b k : Nat) : Nat × Nat :=
  let sum := Nat.add a b
  let z := Nat.div (Nat.mul (Nat.sub a b) 1152921504606846976) sum
  let u := Nat.succ z
  let rem := ceilN (Nat.mul (Nat.mul 2 (Nat.pow u 11)) (Nat.pow sum 2))
    (Nat.mul (Nat.pow 2 600) (Nat.mul (Nat.mul 4 a) b))
  (Nat.add (Nat.mul 2 (loSeries z)) (Nat.mul k 799144290324076111),
   Nat.add (Nat.add (Nat.mul 2 (hiSeries u)) rem) (Nat.mul k 799144290325229033))

theorem core_eq (a b k : Nat) : core a b k = logCore a b k := by rfl

def normalized (a b : Nat) : Nat × Nat :=
  let k := exponent (Nat.div a b)
  let x := Nat.mul b (Nat.pow 2 k)
  cond (Nat.ble x a && Nat.blt a (Nat.mul 2 x) && Nat.ble k 64)
    (x,k) (dblLoop 64 a b 0)

theorem normalized_eq (a b : Nat) : normalized a b = dblLoop 64 a b 0 := by
  unfold normalized
  dsimp only
  generalize exponent (Nat.div a b) = k
  cases h : (Nat.ble (Nat.mul b (Nat.pow 2 k)) a &&
      Nat.blt a (Nat.mul 2 (Nat.mul b (Nat.pow 2 k))) && Nat.ble k 64) with
  | false => rfl
  | true =>
    have good : b * 2 ^ k ≤ a ∧ a < 2 * (b * 2 ^ k) ∧ k ≤ 64 := by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    exact (show (b * 2 ^ k, k) = dblLoop 64 a b 0 by
      simpa only [Nat.zero_add] using (loop_window k a b good.1 good.2.1 64 0 good.2.2).symm)


def ge (a b : Nat) : Nat × Nat :=
  match normalized a b with
  | (x,k) => core a x k

theorem ge_eq (a b : Nat) : ge a b = logMantGe a b := by
  unfold ge logMantGe
  rw [normalized_eq]
  cases dblLoop 64 a b 0 with | mk x k => exact core_eq a x k

end Li2Lean.P0.CA.Frequency.NatCheck.LogTable
end
