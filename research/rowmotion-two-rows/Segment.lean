import Diagonal

namespace LeeTwoRows
open Finset

def segmentState (b t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (t,t)
  | j+1 => (t+1+j,j%(b+1))

theorem segmentState_fst (b t i : ℕ) : (segmentState b t i).1 = t+i := by
  cases i <;> simp [segmentState,Nat.add_assoc,Nat.add_comm 1]

theorem segmentState_injective (b t : ℕ) : Function.Injective (segmentState b t) := by
  intro i j h
  have he := congrArg Prod.fst h
  simpa [segmentState_fst] using he

theorem segment_exact (a b t i : ℕ) (hi : i < a-t+1) :
    (rawTick a b)^[i] (t,t) = segmentState b t i := by
  cases i with
  | zero => rfl
  | succ j => exact offdiag_sequence a b t j (by omega)

def rawSegment (a b t : ℕ) : Finset (ℕ × ℕ) :=
  (range (a-t+1)).image (segmentState b t)

theorem segment_card (a b t : ℕ) : (rawSegment a b t).card = a-t+1 := by
  simp [rawSegment,card_image_of_injective _ (segmentState_injective b t)]

theorem segment_mod (b t i : ℕ) (hi : 0 < i) :
    ((segmentState b t i).2 + t + 1) % (b+1) = (segmentState b t i).1 % (b+1) := by
  cases i with
  | zero => omega
  | succ j =>
    simp only [segmentState, Nat.add_assoc, Nat.mod_add_mod]
    rw [← Nat.add_assoc]
    rw [show j+t+1 = t+1+j by omega, Nat.add_assoc]

theorem segment_neq_diag (b t i : ℕ) (hi : 0 < i) :
    (segmentState b t i).2 < (segmentState b t i).1 := by
  cases i with
  | zero => omega
  | succ j =>
    have h := Nat.mod_le j (b+1)
    simp only [segmentState]
    omega

theorem segment_disjoint (a b s : ℕ) (hs : 0 < s) (hbs : s < b+1) :
    Disjoint (rawSegment a b 0) (rawSegment a b s) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,he⟩ := mem_image.mp hq
  have hfst := congrArg Prod.fst he
  rw [segmentState_fst,segmentState_fst,zero_add] at hfst
  have hi : 0 < i := by omega
  have hj : 0 < j := by
    by_contra! hj
    have hz : j = 0 := by omega
    subst j
    have hd := segment_neq_diag b 0 i hi
    rw [← he] at hd
    exact lt_irrefl _ hd
  have h₁ := segment_mod b 0 i hi
  have h₂ := segment_mod b s j hj
  rw [he] at h₂
  let r := (segmentState b 0 i).2 + 1
  have e : (r+s)%(b+1) = r%(b+1) := by
    dsimp [r]
    rw [show (segmentState b 0 i).2 + 1 + s = (segmentState b 0 i).2 + s + 1 by omega]
    simpa only [Nat.zero_add] using h₂.trans h₁.symm
  have ee := Nat.ModEq.add_left_cancel' r (show (r+s)%(b+1) = (r+0)%(b+1) by simpa using e)
  have es : s % (b+1) = 0 % (b+1) := ee
  simp [Nat.mod_eq_of_lt hbs,hs.ne'] at es

end LeeTwoRows
