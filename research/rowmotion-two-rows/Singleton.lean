import EmptyOrbit

namespace LeeTwoRows
open Finset

def singletonState (p : ℕ × ℕ) : Prop := (corners p.1 p.2).card = 1
instance (p : ℕ × ℕ) : Decidable (singletonState p) := inferInstanceAs (Decidable (_ = 1))

theorem multiples_count (d m : ℕ) (hd : 0 < d) :
    #((range m).filter fun i => i%d=0) = (m+d-1)/d := by
  have h : (range m).filter (fun i => i%d=0) =
      (range ((m+d-1)/d)).image (fun j => j*d) := by
    ext i
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hi,hmod⟩
      have he := Nat.mod_add_div i d
      rw [hmod,zero_add,Nat.mul_comm] at he
      refine ⟨i/d,(Nat.lt_div_iff_mul_lt hd).mpr ?_,he⟩
      rw [he]
      have h' : m+d-1-(d-1)=m := by omega
      rwa [h']
    · rintro ⟨j,hj,rfl⟩
      have ht := (Nat.lt_div_iff_mul_lt hd).mp hj
      exact ⟨by omega,by simp⟩
  rw [h,card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_right hd e),card_range]

theorem segment_singleton (a b t : ℕ) :
    #((rawSegment a b t).filter singletonState) =
      (if 0<t then 1 else 0) + (a-t+b)/(b+1) := by
  unfold rawSegment
  rw [filter_image, card_image_of_injective _ (segmentState_injective b t)]
  have h (j : ℕ) : singletonState (segmentState b t (j+1)) ↔ j%(b+1)=0 := by
    have he := segment_neq_diag b t (j+1) (by omega)
    unfold singletonState
    rw [corners_card,ite_eq_left he]
    simp [segmentState,Nat.pos_iff_ne_zero]
  have h₀ : singletonState (segmentState b t 0) ↔ 0<t := by
    simp [singletonState,segmentState,corners_card]
  have e : (range (a-t+1)).filter (fun i => singletonState (segmentState b t i)) =
      (if 0<t then {0} else ∅) ∪ ((range (a-t)).filter (fun i => i%(b+1)=0)).image Nat.succ := by
    ext i
    cases i with
    | zero => by_cases ht : 0<t <;> simp [h₀,ht]
    | succ j => by_cases ht : 0<t <;> simp [h,mem_range,ht]
  rw [e,card_union_of_disjoint]
  · rw [card_image_of_injective _ Nat.succ_injective,multiples_count _ _ (by omega)]
    rw [show a-t+(b+1)-1=a-t+b by omega]
    split <;> simp
  · rw [disjoint_left]
    intro i hi hj
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    split at hi <;> simp at hi

theorem emptyStates_singleton (a b : ℕ) :
    #((emptyStates a b).filter singletonState) = TwoRow.ones a b := by
  let s := a%(b+1)
  let k := a/(b+1)
  have hk : s + (b+1)*k = a := Nat.mod_add_div a (b+1)
  have hs : s < b+1 := Nat.mod_lt _ (by omega)
  have hceil : (a+b)/(b+1) = k + if s=0 then 0 else 1 := by
    have he : a+b = (s+b)+(b+1)*k := by rw [← hk]; ring
    rw [he,Nat.add_mul_div_left _ _ (by omega)]
    by_cases hz : s=0
    · simp [hz,Nat.div_eq_of_lt (show b<b+1 by omega)]
    have he : (s+b)/(b+1)=1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [he,ite_eq_right hz,Nat.one_add]
  have hb : (a-s+b)/(b+1)=k := by
    have he : a-s+b=b+(b+1)*k := by omega
    rw [he,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (show b<b+1 by omega),zero_add]
  change #((rawSegment a b 0 ∪ if s = 0 then ∅ else rawSegment a b s).filter singletonState)
      = if s=0 then k else 2*k+2
  by_cases hz : s=0
  · rw [ite_eq_left hz,ite_eq_left hz]
    simp [segment_singleton, hceil,hz]
  rw [ite_eq_right hz,ite_eq_right hz,filter_union,card_union_of_disjoint]
  · rw [segment_singleton,segment_singleton]
    simp [show 0<s by omega,hceil,hz,hb]
    omega
  exact (segment_disjoint a b s (by omega) hs).mono (filter_subset _ _) (filter_subset _ _)

end LeeTwoRows
