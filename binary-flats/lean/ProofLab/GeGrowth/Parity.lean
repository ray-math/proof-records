import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Finite binary pattern laws

A point of the sample space is the subset of labels where a row has a one.
No normalization of the masses is needed. All probabilities below are
unnormalized real weights.
-/

namespace ProofLab.GeGrowth

open Finset

variable {E : Type} [DecidableEq E] [Fintype E]

/-- Weight of the exact pattern A on S. -/
noncomputable def mass (p : Finset E → ℝ) (S A : Finset E) : ℝ :=
  ∑ x : Finset E, if x ∩ S = A then p x else 0

/-- Every pattern on S occurs with the same positive weight. -/
def Uniform (p : Finset E → ℝ) (S : Finset E) : Prop :=
  ∀ A ⊆ S, 0 < mass p S A ∧ mass p S A = mass p S ∅

variable {p : Finset E → ℝ} {S T C A : Finset E} {i a y : E}

theorem mass_split (p : Finset E → ℝ) (hi : i ∉ S) (ha : i ∉ A) :
    mass p S A = mass p (insert i S) A + mass p (insert i S) (insert i A) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hx : i ∈ x
  · have hn : insert i (x ∩ S) ≠ A := fun h => ha (h ▸ mem_insert_self ..)
    have he : insert i (x ∩ S) = insert i A ↔ x ∩ S = A := by
      refine ⟨fun h => ?_, congrArg _⟩
      have he := congrArg (fun s : Finset E => s.erase i) h
      simpa [erase_insert ha, erase_insert (show i ∉ x ∩ S from fun hi' => hi (mem_inter.mp hi').2)]
        using he
    simp [inter_insert_of_mem hx, hn, he]
  · have hn : x ∩ S ≠ insert i A :=
      fun h => hx (mem_inter.mp (h.symm ▸ mem_insert_self .. : i ∈ x ∩ S)).1
    simp [inter_insert_of_notMem hx, hn]

theorem Uniform.erase (hu : Uniform p S) (hi : i ∈ S) : Uniform p (S.erase i) := by
  intro A hA
  have hia : i ∉ A := fun h => notMem_erase _ _ (hA h)
  rw [mass_split p (notMem_erase i S) hia, mass_split p (notMem_erase i S) (notMem_empty i),
      insert_erase hi]
  have hsub := hA.trans (erase_subset i S)
  have h1 := hu A hsub
  have h2 := hu (insert i A) (insert_subset hi hsub)
  exact ⟨add_pos h1.1 h2.1, by rw [h1.2, h2.2, (hu (insert i ∅) (by simpa)).2]⟩

theorem Uniform.mono (hu : Uniform p S) (h : T ⊆ S) : Uniform p T := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases he : S ⊆ T
    · rwa [Subset.antisymm h he]
    obtain ⟨j, hjs, hjt⟩ := exists_of_ssubset (show T ⊂ S from ⟨h, he⟩)
    exact ih _ (erase_ssubset hjs) (hu.erase hjs) (subset_erase.mpr ⟨h, hjt⟩)


/-- The support of the law avoids singleton traces on D. -/
def NoSingle (p : Finset E → ℝ) (D : Finset E) : Prop :=
  ∀ x, p x ≠ 0 → ∀ e, x ∩ D ≠ {e}

variable {D : Finset E}

theorem mass_congr {A' : Finset E}
    (h : ∀ x, p x ≠ 0 → (x ∩ S = A ↔ x ∩ T = A')) :
    mass p S A = mass p T A' := by
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  · simp [h x hx]

omit [Fintype E] in
theorem NoSingle.hit (h : NoSingle p D) (hx : p A ≠ 0) (ha : a ∈ D)
    (hs : D ⊆ insert a S) (hz : A ∩ S = ∅) : a ∉ A := by
  intro ham
  apply h A hx a
  ext b
  simp only [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hb,hd⟩
    rcases mem_insert.mp (hs hd) with he | he
    · exact he
    · exact False.elim (notMem_empty b (hz ▸ mem_inter.mpr ⟨hb,he⟩))
  · rintro rfl
    exact ⟨ham,ha⟩

theorem mass_empty_exchange (h : NoSingle p D) (ha : a ∈ D) (hy : y ∈ D)
    (hs : D ⊆ insert a (insert y C)) :
    mass p (insert a C) ∅ = mass p (insert y C) ∅ := by
  have hs' : D ⊆ insert y (insert a C) := by rwa [insert_comm]
  apply mass_congr
  intro x hx
  constructor
  · intro hz
    rw [inter_insert_of_notMem (h.hit hx hy hs' hz)]
    exact Finset.eq_empty_of_forall_notMem (fun b hb => notMem_empty b
      (hz ▸ mem_inter.mpr ⟨(mem_inter.mp hb).1, mem_insert_of_mem (mem_inter.mp hb).2⟩))
  · intro hz
    rw [inter_insert_of_notMem (h.hit hx ha hs hz)]
    exact Finset.eq_empty_of_forall_notMem (fun b hb => notMem_empty b
      (hz ▸ mem_inter.mpr ⟨(mem_inter.mp hb).1, mem_insert_of_mem (mem_inter.mp hb).2⟩))

/-- Uniformity on the anchor and conditional uniformity on the incoming
basis force full uniformity there, including both values of the new bit. -/
theorem uniform_exchange (ha : a ∉ C) (hy : y ∉ C)
    (hu : Uniform p (insert a C))
    (hs : NoSingle p D) (haD : a ∈ D) (hyD : y ∈ D) (hD : D ⊆ insert a (insert y C))
    (h0 : ∀ A ⊆ C, mass p (insert y C) A = mass p (insert y C) ∅)
    (h1 : ∀ A ⊆ C, mass p (insert y C) (insert y A) = mass p (insert y C) {y}) :
    Uniform p (insert y C) := by
  have he := mass_empty_exchange hs haD hyD hD
  have hpos : 0 < mass p (insert y C) ∅ := he ▸ (hu ∅ (empty_subset _)).1
  have he1 : mass p (insert y C) {y} = mass p (insert y C) ∅ := by
    have eq := (mass_split p ha (notMem_empty a)).symm.trans (mass_split p hy (notMem_empty y))
    rw [(hu (insert a ∅) (by simp)).2, he] at eq
    exact (add_left_cancel eq).symm
  intro A hA
  have heq : mass p (insert y C) A = mass p (insert y C) ∅ := by
    by_cases h : y ∈ A
    · have hsub : A.erase y ⊆ C := by
        intro b hb
        exact (mem_insert.mp (hA (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
      exact (insert_erase h) ▸ (h1 (A.erase y) hsub).trans he1
    · exact h0 A fun b hb => (mem_insert.mp (hA hb)).resolve_left (fun e => h (e ▸ hb))
  exact ⟨heq.symm ▸ hpos,heq⟩


theorem NoSingle.singleton_mass (h : NoSingle p D) (i : E) : mass p D {i} = 0 := by
  refine Finset.sum_eq_zero ?_
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  · simp [h x hx]

/-- Adjacent vertices of the circuit cube have weights adding to the
empty vertex weight. Moving across an edge switches the two possibilities. -/
theorem circuit_mass (hn : NoSingle p D)
    (hu : ∀ i ∈ D, Uniform p (D.erase i)) (hA : A ⊆ D) :
    (mass p D A = mass p D ∅ ∧ (A.card : ZMod 2) = 0) ∨
    (mass p D A = 0 ∧ (A.card : ZMod 2) = 1) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    obtain ⟨hiD,hAD⟩ := Finset.insert_subset_iff.mp hA
    have eq := (hu i hiD A (subset_erase.mpr ⟨hAD, hi⟩)).2
    rw [mass_split p (notMem_erase i D) hi, mass_split p (notMem_erase i D) (notMem_empty i),
        insert_erase hiD, show insert i (∅ : Finset E) = {i} from rfl, hn.singleton_mass, add_zero] at eq
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rcases ih hAD with ⟨he, hc⟩ | ⟨he,hc⟩
    · exact Or.inr ⟨by linarith, by rw [hc,zero_add]⟩
    · exact Or.inl ⟨by linarith, by rw [hc]; decide⟩

theorem mass_pos_of_row (hp : ∀ x, 0 ≤ p x) (hx : p A ≠ 0) (S : Finset E) :
    0 < mass p S (A ∩ S) := by
  unfold mass
  apply Finset.sum_pos'
  · intro x _
    split
    · exact hp x
    · exact le_rfl
  · exact ⟨A, mem_univ _, by simpa using (hp A).lt_of_ne (Ne.symm hx)⟩

theorem circuit_parity (hp : ∀ x, 0 ≤ p x) (hn : NoSingle p D)
    (hu : ∀ i ∈ D, Uniform p (D.erase i)) (hx : p A ≠ 0) :
    ((A ∩ D).card : ZMod 2) = 0 := by
  rcases circuit_mass hn hu (inter_subset_right (s₁ := A) (s₂ := D)) with h | h
  · exact h.2
  · exact ((mass_pos_of_row hp hx D).ne' h.1).elim

theorem mass_witness (h : 0 < mass p S A) : ∃ x, p x ≠ 0 ∧ x ∩ S = A := by
  by_contra! hf
  have he : mass p S A = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _
    by_cases hx : p x = 0
    · simp [hx]
    · simp [hf x hx]
  exact h.ne' he

/-- Columns indexed by the labels. Zero-weight rows are discarded by
setting them to zero rather than changing the ambient vector space. -/
noncomputable def bitColumn (p : Finset E → ℝ) (i : E) (x : Finset E) : ZMod 2 :=
  if p x = 0 then 0 else if i ∈ x then 1 else 0

theorem circuit_sum_zero (hp : ∀ x, 0 ≤ p x) (hn : NoSingle p D)
    (hu : ∀ i ∈ D, Uniform p (D.erase i)) :
    ∑ i ∈ D, bitColumn p i = 0 := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : p x = 0
  · simp [bitColumn, hx]
  · simp only [bitColumn, ite_eq_right hx, Pi.zero_apply, sum_boole, filter_mem_eq_inter]
    rw [inter_comm]
    exact circuit_parity hp hn hu hx

theorem Uniform.linearIndependent (hu : Uniform p S) :
    LinearIndependent (ZMod 2) (fun i : ↥S => bitColumn p i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨x, hx, he⟩ := mass_witness (hu {i.val} (singleton_subset_iff.mpr i.property)).1
  have heq : ∀ j : ↥S, j.val ∈ x ↔ j = i := by
    intro j
    rw [← Subtype.val_inj, ← mem_singleton, ← he, mem_inter, and_iff_left j.property]
  have hev := congrFun hg x
  rw [Finset.sum_apply] at hev
  simpa [bitColumn, hx, heq] using hev


/-- A finite independence system is represented by binary columns when
its independent subsets are precisely the linearly independent subfamilies. -/
def HasBinaryColumns (Ind : Finset E → Prop) : Prop :=
  ∃ col : E → (Finset E → ZMod 2), ∀ S : Finset E,
    Ind S ↔ LinearIndependent (ZMod 2) (fun i : ↥S => col i.val)

omit [DecidableEq E] [Fintype E] in
theorem not_linearIndependent_of_circuit {col : E → (Finset E → ZMod 2)}
    (hne : D.Nonempty) (hs : D ⊆ S) (hz : ∑ i ∈ D, col i = 0) :
    ¬ LinearIndependent (ZMod 2) (fun i : ↥S => col i.val) := by
  intro hl
  let f : ↥D → ↥S := fun i => ⟨i.val, hs i.property⟩
  have hfi : Function.Injective f := fun i j hij => Subtype.ext (congrArg (fun t : ↥S => t.val) hij)
  have hli : LinearIndependent (ZMod 2) (fun i : ↥D => col i.val) := hl.comp f hfi
  have hz' : ∑ i : ↥D, (1 : ZMod 2) • col i.val = 0 := by
    simpa only [one_smul] using (D.sum_subtype (p := fun i => i ∈ D)
      (fun i => Iff.rfl) col).symm.trans hz
  obtain ⟨j,hj⟩ := hne
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hli (fun _ => 1) hz' ⟨j,hj⟩)

variable {Ind Base Circuit : Finset E → Prop}

/-- All structural hypotheses here are incidence properties of finite
matroids. They are explicit to isolate the probability argument. -/
theorem binary_of_uniform_bases (hp : ∀ x, 0 ≤ p x)
    (hext : ∀ S, Ind S → ∃ B, Base B ∧ S ⊆ B)
    (hdep : ∀ S, ¬ Ind S → ∃ D, Circuit D ∧ D.Nonempty ∧ D ⊆ S)
    (hdel : ∀ D, Circuit D → ∀ i ∈ D, Ind (D.erase i))
    (hn : ∀ D, Circuit D → NoSingle p D)
    (hu : ∀ B, Base B → Uniform p B) : HasBinaryColumns Ind := by
  refine ⟨bitColumn p, fun S => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨B,hB,hs⟩ := hext S h
    exact ((hu B hB).mono hs).linearIndependent
  · intro hli
    by_contra hd
    obtain ⟨D,hD,hne,hs⟩ := hdep S hd
    apply not_linearIndependent_of_circuit hne hs _ hli
    apply circuit_sum_zero hp (hn D hD)
    intro i hi
    obtain ⟨B,hB,hsub⟩ := hext _ (hdel D hD i hi)
    exact (hu B hB).mono hsub


/-! ## Only exchanges with the anchor need conditional counting

The support is a linear code. To see this, add two rows on the anchor,
lift the resulting anchor word using uniformity, and extend the equality
to each remaining coordinate by the corresponding fundamental circuit.
-/

/-- Every outside point is in a circuit spanned by the given set. -/
def SpansBy (Circuit : Finset E → Prop) (S : Finset E) : Prop :=
  ∀ i ∉ S, ∃ D, Circuit D ∧ i ∈ D ∧ D ⊆ insert i S

/-- The local uniformity needed to extend a binary row from the anchor. -/
def FundamentalUniform (p : Finset E → ℝ) (Circuit : Finset E → Prop) (S : Finset E) : Prop :=
  ∀ i ∉ S, ∀ D, Circuit D → i ∈ D → D ⊆ insert i S → ∀ j ∈ D, Uniform p (D.erase j)

def RowAdditive (p : Finset E → ℝ) : Prop :=
  ∀ x, p x ≠ 0 → ∀ y, p y ≠ 0 → ∃ z, p z ≠ 0 ∧
    ∀ i, bitColumn p i z = bitColumn p i x + bitColumn p i y

theorem row_additive (hp : ∀ x, 0 ≤ p x) (hn : ∀ D, Circuit D → NoSingle p D)
    (hu : Uniform p A) (hf : SpansBy Circuit A)
    (hloc : FundamentalUniform p Circuit A) : RowAdditive p := by
  intro x hx y hy
  let f := fun i => bitColumn p i x + bitColumn p i y
  let pat := A.filter (fun i => f i = 1)
  obtain ⟨z,hz,hzA⟩ := mass_witness (hu pat (filter_subset _ _)).1
  have he : ∀ i ∈ A, bitColumn p i z = f i := by
    intro i hi
    have hiz : i ∈ z ↔ f i = 1 := by
      have e := Finset.ext_iff.mp hzA i
      simpa [pat, hi] using e
    have hbit : ∀ c : ZMod 2, (if c = 1 then 1 else 0) = c := by decide
    simp only [bitColumn, ite_eq_right hz, hiz]
    exact hbit _
  refine ⟨z,hz,fun i => ?_⟩
  by_cases hi : i ∈ A
  · exact he i hi
  obtain ⟨D,hD,hid,hs⟩ := hf i hi
  have hsum : ∑ j ∈ D, bitColumn p j = 0 :=
    circuit_sum_zero hp (hn D hD) (hloc i hi D hD hid hs)
  have hzsum : ∀ t, bitColumn p i t + ∑ j ∈ D.erase i, bitColumn p j t = 0 := by
    intro t
    rw [← sum_insert (s := D.erase i) (f := fun j => bitColumn p j t) (notMem_erase i D),insert_erase hid, ← Finset.sum_apply, hsum]
    rfl
  have heu : ∑ j ∈ D.erase i, bitColumn p j z =
      ∑ j ∈ D.erase i, bitColumn p j x + ∑ j ∈ D.erase i, bitColumn p j y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    exact he j ((mem_insert.mp (hs (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1)
  apply add_right_cancel (b := ∑ j ∈ D.erase i, bitColumn p j z)
  rw [hzsum z, heu, add_add_add_comm, hzsum x, hzsum y, add_zero]


omit [Fintype E] in
theorem RowAdditive.projection_injective (add : RowAdditive p)
    (hn : ∀ D, Circuit D → NoSingle p D) (hf : SpansBy Circuit S)
    {x y : Finset E} (hx : p x ≠ 0) (hy : p y ≠ 0) (he : x ∩ S = y ∩ S) :
    x = y := by
  obtain ⟨z,hz,hadd⟩ := add x hx y hy
  have hzero : z ∩ S = ∅ := by
    refine Finset.eq_empty_of_forall_notMem ?_
    intro i hi
    obtain ⟨hiz,hiS⟩ := mem_inter.mp hi
    have hxy : (i ∈ x ↔ i ∈ y) := by simpa [hiS] using Finset.ext_iff.mp he i
    have h := hadd i
    by_cases hiy : i ∈ y
    · simp [bitColumn,hz,hx,hy,hiz,hiy,hxy] at h
    · simp [bitColumn,hz,hx,hy,hiz,hiy,hxy] at h
  have hem : ∀ i, i ∉ z := by
    intro i
    by_cases hi : i ∈ S
    · exact fun hiz => notMem_empty i (hzero ▸ mem_inter.mpr ⟨hiz,hi⟩)
    obtain ⟨D,hD,hid,hs⟩ := hf i hi
    exact (hn D hD).hit hz hid hs hzero
  ext i
  have eq := hadd i
  by_cases hix : i ∈ x <;> by_cases hiy : i ∈ y <;>
    simp [bitColumn,hx,hy,hz,hem,hix,hiy] at eq ⊢

theorem RowAdditive.mass (add : RowAdditive p)
    (hn : ∀ D, Circuit D → NoSingle p D) (hf : SpansBy Circuit S)
    {x : Finset E} (hx : p x ≠ 0) :
    mass p S (x ∩ S) = p x := by
  unfold ProofLab.GeGrowth.mass
  rw [sum_eq_single x]
  · simp
  · intro y _ hne
    by_cases hy : p y = 0
    · simp [hy]
    · exact ite_eq_right (fun h => hne (add.projection_injective hn hf hy hx h))
  · simp

theorem RowAdditive.uniform (add : RowAdditive p)
    (hn : ∀ D, Circuit D → NoSingle p D) (ha : SpansBy Circuit A)
    (hu : Uniform p A) (hf : SpansBy Circuit S) (heq : S.card = A.card) :
    Uniform p S := by
  classical
  let R := Finset.univ.filter (fun x => p x ≠ 0)
  have he : A.powerset ⊆ R.image (fun x => x ∩ A) := by
    intro t ht
    obtain ⟨x,hx,hxt⟩ := mass_witness (hu t (mem_powerset.mp ht)).1
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,hxt⟩
  have hinj : Set.InjOn (fun x => x ∩ S) ↑R := by
    intro x hx y hy hxy
    exact add.projection_injective hn hf (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy
  have him : R.image (fun x => x ∩ S) = S.powerset := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x,_,rfl⟩ := mem_image.mp ht
      exact mem_powerset.mpr inter_subset_right
    · rw [Finset.card_image_iff.mpr hinj, card_powerset, heq, ← card_powerset]
      exact le_trans (card_le_card he) card_image_le
  have hm : ∀ T ⊆ S, ProofLab.GeGrowth.mass p S T = ProofLab.GeGrowth.mass p A ∅ := by
    intro t ht
    have ht' := mem_powerset.mpr ht
    rw [← him] at ht'
    obtain ⟨x,hxr,rfl⟩ := mem_image.mp ht'
    have hx := (mem_filter.mp hxr).2
    rw [add.mass hn hf hx, ← add.mass hn ha hx]
    exact (hu _ inter_subset_right).2
  intro t ht
  rw [hm _ ht, hm _ (empty_subset _)]
  exact ⟨(hu _ (empty_subset _)).1,rfl⟩


theorem uniform_of_anchor (hp : ∀ x, 0 ≤ p x) (hn : ∀ D, Circuit D → NoSingle p D)
    (ha : Uniform p A) (hf : SpansBy Circuit A) (hloc : FundamentalUniform p Circuit A)
    (hs : SpansBy Circuit S) (hcard : S.card = A.card) : Uniform p S :=
  (row_additive hp hn ha hf hloc).uniform hn hf ha hs hcard

theorem binary_of_anchor (hp : ∀ x, 0 ≤ p x)
    (hext : ∀ S, Ind S → ∃ B, Base B ∧ S ⊆ B)
    (hdep : ∀ S, ¬ Ind S → ∃ D, Circuit D ∧ D.Nonempty ∧ D ⊆ S)
    (hdel : ∀ D, Circuit D → ∀ i ∈ D, Ind (D.erase i))
    (hn : ∀ D, Circuit D → NoSingle p D)
    (hA : Base A) (ha : Uniform p A) (heq : ∀ B, Base B → B.card = A.card)
    (hfund : ∀ B, Base B → SpansBy Circuit B)
    (hloc : FundamentalUniform p Circuit A) : HasBinaryColumns Ind :=
  binary_of_uniform_bases hp hext hdep hdel hn fun B hB =>
    uniform_of_anchor hp hn ha (hfund _ hA) hloc (hfund B hB) (heq B hB)

/-- Uniformity of the shared bits conditional on either value of the
incoming bit. A conditioning event of weight zero also obeys the identities. -/
def ConditionalBits (p : Finset E → ℝ) (C : Finset E) (y : E) : Prop :=
  (∀ T ⊆ C, mass p (insert y C) T = mass p (insert y C) ∅) ∧
  (∀ T ⊆ C, mass p (insert y C) (insert y T) = mass p (insert y C) {y})

theorem fundamental_uniform (hn : ∀ D, Circuit D → NoSingle p D)
    (ha : Uniform p A)
    (hex : ∀ y ∉ A, ∀ D, Circuit D → y ∈ D → D ⊆ insert y A →
      ∀ i ∈ D, i ≠ y → Base (insert y (A.erase i)))
    (hc : ∀ y ∉ A, ∀ i ∈ A, Base (insert y (A.erase i)) → ConditionalBits p (A.erase i) y) :
    FundamentalUniform p Circuit A := by
  intro y hy D hD hyD hs i hiD
  by_cases hei : i = y
  · subst i
    exact ha.mono (fun j hj => (mem_insert.mp (hs (mem_erase.mp hj).2)).resolve_left
      (mem_erase.mp hj).1)
  have hi := (mem_insert.mp (hs hiD)).resolve_left hei
  obtain ⟨h0,h1⟩ := hc _ hy _ hi (hex y hy D hD hyD hs i hiD hei)
  have hs' : D ⊆ insert i (insert y (A.erase i)) := by
    rwa [insert_comm, insert_erase hi]
  have hsub : D.erase i ⊆ insert y (A.erase i) := by
    intro b hb
    exact (mem_insert.mp (hs' (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
  exact (uniform_exchange (notMem_erase i A) (fun h => hy (mem_erase.mp h).2)
    (by rwa [insert_erase hi]) (hn D hD) hiD hyD hs' h0 h1).mono hsub

end ProofLab.GeGrowth
