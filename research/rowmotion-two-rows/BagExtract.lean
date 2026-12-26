import Area

namespace LeeTwoRows
open Finset

noncomputable def emptyProfile (D : YoungDiagram) : Multiset ℕ :=
  (leeOrbit D ∅).val.map Finset.card

theorem extract_emptyProfile (D : YoungDiagram) :
    (leeBag D).filter (fun s => 0 ∈ s) = {emptyProfile D} := by
  classical
  have hA : (∅ : Finset (ℕ × ℕ)) ∈ RowMotion.antiT D := by simp [RowMotion.antiT]
  have hO : leeOrbit D ∅ ∈ RowMotion.classes D := mem_image_of_mem _ hA
  have h0 : (∅ : Finset (ℕ × ℕ)) ∈ leeOrbit D ∅ :=
    mem_filter.mpr ⟨(RowMotion.antiT_eq D) ▸ hA,0,rfl⟩
  have he (O : Finset (Finset (ℕ × ℕ))) : 0 ∈ O.val.map Finset.card ↔ ∅ ∈ O := by
    constructor
    · intro hm
      obtain ⟨A,hA,hz⟩ := Multiset.mem_map.mp hm
      change A ∈ O at hA
      rwa [card_eq_zero.mp hz] at hA
    · intro hm
      exact Multiset.mem_map.mpr ⟨∅,hm,card_empty⟩
  have hfilter : (RowMotion.classes D).filter (fun O => 0 ∈ O.val.map Finset.card) =
      {leeOrbit D ∅} := by
    ext O
    simp only [mem_filter,he,mem_singleton]
    constructor
    · rintro ⟨hm,hz⟩
      by_contra hne
      exact (Finset.disjoint_left.mp (RowMotion.classes_disjoint D hm hO hne)) hz h0
    · rintro rfl
      exact ⟨hO,h0⟩
  change ((RowMotion.classes D).val.map (fun O => O.val.map Finset.card)).filter _ = _
  rw [Multiset.filter_map]
  change ((RowMotion.classes D).filter (fun O => 0 ∈ O.val.map Finset.card)).val.map _ = _
  rw [hfilter]
  rfl

theorem emptyProfile_eq {D E : YoungDiagram} (h : leeBag D = leeBag E) :
    emptyProfile D = emptyProfile E := by
  have e := congrArg (fun s : Multiset (Multiset ℕ) => s.filter (fun t => 0 ∈ t)) h
  rw [extract_emptyProfile,extract_emptyProfile] at e
  exact Multiset.singleton_inj.mp e

theorem emptyProfile_card (D : YoungDiagram) :
    (emptyProfile D).card = (leeOrbit D ∅).card := by simp [emptyProfile]

theorem emptyProfile_singletons (D : YoungDiagram) :
    (emptyProfile D).count 1 = ((leeOrbit D ∅).filter (fun A => A.card = 1)).card := by
  simp only [emptyProfile,Multiset.count_map,Finset.card,eq_comm]
  rfl

end LeeTwoRows
