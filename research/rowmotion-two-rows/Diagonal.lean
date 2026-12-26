import Equiv

namespace LeeTwoRows

def rawTick (a b : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  (max (nextTop a q.1) (nextBottom b q.1 q.2), nextBottom b q.1 q.2)

theorem rawTick_offdiag {a b x y : ℕ} (hx : x < a) (hy : y ≤ b) (hxy : y < x) :
    rawTick a b (x,y) = (x+1,(y+1)%(b+1)) := by
  by_cases h : y < b
  · have hm := Nat.mod_eq_of_lt (show y+1 < b+1 by omega)
    simp [rawTick,nextTop,nextBottom,hx,h,hxy,hm,max_eq_left (show y+1 ≤ x+1 by omega)]
  · have e : y = b := by omega
    subst y
    simp [rawTick,nextTop,nextBottom,hx]

theorem rawTick_last {a b y : ℕ} (hy : y ≤ b) (hxy : y < a) :
    rawTick a b (a,y) = ((y+1)%(b+1),(y+1)%(b+1)) := by
  by_cases h : y < b
  · have hm := Nat.mod_eq_of_lt (show y+1 < b+1 by omega)
    simp [rawTick,nextTop,nextBottom,h,hxy,hm]
  · have e : y = b := by omega
    subst y
    simp [rawTick,nextTop,nextBottom]

theorem rawTick_diag {a b t : ℕ} (ht : t < a) :
    rawTick a b (t,t) = (t+1,0) := by
  simp [rawTick,nextTop,nextBottom,ht]

theorem offdiag_sequence (a b t j : ℕ) (h : t+j < a) :
    (rawTick a b)^[j+1] (t,t) = (t+1+j,j%(b+1)) := by
  induction j with
  | zero =>
    simpa using rawTick_diag (a := a) (b := b) (t := t) (by omega)
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    have hm := Nat.mod_lt j (show 0 < b+1 by omega)
    have hl := Nat.mod_le j (b+1)
    rw [rawTick_offdiag (by omega) (by omega) (by omega)]
    congr 1
    exact (Nat.mod_add_mod j (b+1) 1)

theorem diagonal_return (a b t : ℕ) (ht : t ≤ a) :
    (rawTick a b)^[a-t+1] (t,t) = ((a-t)%(b+1),(a-t)%(b+1)) := by
  by_cases he : t = a
  · subst t
    simp [rawTick,nextTop,nextBottom]
  have hpos : 0 < a-t := by omega
  let j := a-t-1
  have hj : t+j < a := by dsimp [j]; omega
  have heq : a-t+1 = j+1+1 := by dsimp [j]; omega
  have hv : t+1+j = a := by dsimp [j]; omega
  rw [heq, Function.iterate_succ_apply',offdiag_sequence a b t j hj, hv]
  have hm := Nat.mod_lt j (show 0 < b+1 by omega)
  have hl := Nat.mod_le j (b+1)
  rw [rawTick_last (by omega) (by omega),Nat.mod_add_mod,show j+1=a-t by omega]

theorem tick_as_raw (a b : ℕ) (h : b ≤ a) (q : State a b) (k : ℕ) :
    ((tick a b h)^[k] q).val = (rawTick a b)^[k] q.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

end LeeTwoRows
