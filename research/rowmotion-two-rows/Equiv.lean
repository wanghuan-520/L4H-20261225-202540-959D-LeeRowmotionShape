import Encoding
import Next

namespace LeeTwoRows

abbrev State (a b : ℕ) := {q : ℕ × ℕ // q.1 ≤ a ∧ q.2 ≤ b ∧ q.2 ≤ q.1}

noncomputable def stateEquiv (a b : ℕ) (h : b ≤ a) :
    State a b ≃ {A : Finset Cell // A ∈ leeAntichains (board a b h)} := by
  apply Equiv.ofBijective (fun q => ⟨corners q.val.1 q.val.2,
    corners_anti a b h _ _ q.property.1 q.property.2.1 q.property.2.2⟩)
  constructor
  · intro q p he
    have hh := corners_injective q.property.2.2 p.property.2.2 (congrArg Subtype.val he)
    exact Subtype.ext (Prod.ext hh.1 hh.2)
  · intro A
    obtain ⟨x,y,hx,hy,hyx,he⟩ := recover_corners a b h A.val A.property
    exact ⟨⟨(x,y),hx,hy,hyx⟩,Subtype.ext he.symm⟩

def tick (a b : ℕ) (h : b ≤ a) (q : State a b) : State a b := by
  let u := nextTop a q.val.1
  let v := nextBottom b q.val.1 q.val.2
  have ht : u ≤ a := by dsimp [u,nextTop]; split <;> omega
  have hb : v ≤ b := by dsimp [v,nextBottom]; split <;> omega
  exact ⟨(max u v,v),max_le ht (hb.trans h),hb,le_max_right _ _⟩

theorem tick_commutes (a b : ℕ) (h : b ≤ a) (q : State a b) :
    leeNext (board a b h) (corners q.val.1 q.val.2) =
      corners (tick a b h q).val.1 (tick a b h q).val.2 :=
  next_formula a b h _ _ q.property.1 q.property.2.1 q.property.2.2

theorem tick_iterate (a b : ℕ) (h : b ≤ a) (q : State a b) (k : ℕ) :
    (leeNext (board a b h))^[k] (corners q.val.1 q.val.2) =
      corners (((tick a b h)^[k] q).val.1) (((tick a b h)^[k] q).val.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,tick_commutes]

end LeeTwoRows
