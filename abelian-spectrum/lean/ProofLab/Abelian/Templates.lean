import ProofLab.Abelian.Data
import ProofLab.Abelian.Symmetry

/-! Coverage of the required sums and decoding of individual blocks. -/
namespace ProofLab.Abelian

@[simp] theorem length_K : K.length = 85 := rfl
@[simp] theorem length_KL : KL.length = 85 := rfl
@[simp] theorem length_KR : KR.length = 85 := rfl

theorem length_K109 {w : Word} (hw : w ∈ K109) : w.length = 109 := by
  have h : ∀ v ∈ K109, v.length = 109 := by decide +kernel
  exact h w hw

private theorem sum_of_lengths {L R : List Word} {n : ℕ}
    (h : ∃ i ∈ L.map List.length, ∃ j ∈ R.map List.length, i + j = n) :
    ∃ l ∈ L, ∃ r ∈ R, l.length + r.length = n := by
  obtain ⟨i,hi,j,hj,e⟩ := h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
  exact ⟨l,hl,r,hr,e⟩

theorem sum85 {n : ℕ} (lo : 86 ≤ n) (hi : n ≤ 170) :
    ∃ l ∈ L85, ∃ r ∈ R85, l.length + r.length = n := by
  have h : ∀ k : Fin 85, ∃ i ∈ L85.map List.length, ∃ j ∈ R85.map List.length,
      i + j = 86 + k.val := by decide +kernel
  have e := h ⟨n-86, by omega⟩
  simpa [Nat.add_sub_of_le lo] using sum_of_lengths e

theorem sum109 {n : ℕ} (lo : 110 ≤ n) (hi : n ≤ 218) :
    ∃ l ∈ L109, ∃ r ∈ R109, l.length + r.length = n := by
  have h : ∀ k : Fin 109, ∃ i ∈ L109.map List.length, ∃ j ∈ R109.map List.length,
      i + j = 110 + k.val := by decide +kernel
  have e := h ⟨n-110, by omega⟩
  simpa [Nat.add_sub_of_le lo] using sum_of_lengths e

theorem separate109 {l r : Word} (hl : l ∈ L109) (hr : r ∈ R109) :
    SeparateEnds l r := by
  have left : ∀ u ∈ L109, 16 ≤ u.length ∧ ∀ c : Letter, c ∈ u := by decide +kernel
  have right : ∀ u ∈ R109, 16 ≤ u.length ∧ ∀ c : Letter, c ∈ u := by decide +kernel
  have diff : ∀ u ∈ L109, ∀ v ∈ R109, signature u ≠ signature v.reverse := by decide +kernel
  exact ⟨(left l hl).1, (right r hr).1, (left l hl).2, (right r hr).2, diff l hl r hr⟩

def inner109 (i : Fin 12) : Word := K109[i.val]'(by change i.val < 12; exact i.isLt)

theorem inner109_mem (i : Fin 12) : inner109 i ∈ K109 :=
  List.getElem_mem _

theorem inner109_injective {i j : Fin 12} {a b : Letter}
    (h : rotateWord (inner109 i) a = rotateWord (inner109 j) b) :
    i = j ∧ a = b := by
  have head : ∀ k : Fin 12, (inner109 k).head? = some 0 := by decide +kernel
  have hab := congrArg List.head? h
  have : a = b := by simpa [rotateWord, head] using hab
  subst b
  have e : inner109 i = inner109 j :=
    List.map_injective_iff.mpr (Equiv.addRight a).injective h
  have inj : ∀ x y : Fin 12, inner109 x = inner109 y → x = y := by decide +kernel
  exact ⟨inj i j e, rfl⟩

/-- The explicit end blocks agree with the deletion and attachment tables. -/
theorem edit_tables :
    KL = [2,3] ++ K.drop 2 ∧ KR = K.take (85-3) ++ [3,1,3] ∧
    L85 = L85Edits.map (fun p => p.2 ++ K.drop p.1) ∧
    R85 = R85Edits.map (fun p => K.take (85-p.1) ++ p.2) ∧
    L109 = L109Edits.map (fun p => p.2 ++ (inner109 0).drop p.1) ∧
    R109 = R109Edits.map (fun p => (inner109 0).take (109-p.1) ++ p.2) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProofLab.Abelian
