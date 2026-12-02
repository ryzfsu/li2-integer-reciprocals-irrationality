module

@[expose] public section

namespace Li2Lean.P0.Q11Data.DyadicCertificate

theorem natMulPowPos (m k : Nat) (hm : 0 < m) : 0 < m * 2 ^ k :=
  Nat.mul_pos hm (Nat.pow_pos (by decide : 0 < 2))

theorem natPos (n : Nat) : 0 < n + 1 :=
  Nat.succ_pos n

theorem intMulPowNe (m k : Nat) (hm : 0 < m) :
    Int.ofNat (m * 2 ^ k) ≠ 0 :=
  fun h => (Nat.ne_of_gt (natMulPowPos m k hm)) (Int.ofNat.inj h)

theorem intLe (a b : Int) (k : Nat) (h : b - a = Int.ofNat k) : a ≤ b := by
  show Int.NonNeg (b - a)
  rw [h]
  exact Int.NonNeg.mk k

theorem intLt (a b : Int) (k : Nat) (h : b - (a + 1) = Int.ofNat k) : a < b := by
  show Int.NonNeg (b - (a + 1))
  rw [h]
  exact Int.NonNeg.mk k

end Li2Lean.P0.Q11Data.DyadicCertificate
