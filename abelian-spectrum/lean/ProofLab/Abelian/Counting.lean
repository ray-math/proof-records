import ProofLab.Abelian.Words
import Mathlib.Data.Fintype.Perm

/-! Finite counts, alphabet permutations, and the elementary growth argument. -/
namespace ProofLab.Abelian

instance finiteClassAt (P : Word → Prop) (n : ℕ) : Finite (ClassAt P n) :=
  Finite.of_injective (β := List.Vector Letter n)
    (fun w : ClassAt P n => (⟨w.val, w.property.1⟩ : List.Vector Letter n))
    (fun _ _ h => Subtype.ext (congrArg (fun v : List.Vector Letter n => v.val) h))

theorem number_mono {P Q : Word → Prop} (h : ∀ w, P w → Q w) (n : ℕ) :
    number P n ≤ number Q n :=
  Nat.card_le_card_of_injective
    (fun w : ClassAt P n => (⟨w.val, w.property.1, h _ w.property.2⟩ : ClassAt Q n))
    (fun _ _ e => Subtype.ext (congrArg (fun v : ClassAt Q n => v.val) e))

theorem avoids_number_add (m n : ℕ) :
    number Avoids (m+n) ≤ number Avoids m * number Avoids n := by
  let split (w : ClassAt Avoids (m+n)) : ClassAt Avoids m × ClassAt Avoids n :=
    (⟨w.val.take m, by simp [w.property.1], avoids_take w.property.2 m⟩,
     ⟨w.val.drop m, by simp [w.property.1],
       avoids_factor (u := w.val.take m) (v := []) (by simpa using w.property.2)⟩)
  unfold number
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective split
  intro x y e
  have h := congrArg (fun t : ClassAt Avoids m × ClassAt Avoids n => t.1.val ++ t.2.val) e
  exact Subtype.ext (by simpa [split] using h)

theorem avoids_number_mul (m k : ℕ) :
    number Avoids (m*k) ≤ number Avoids k ^ m := by
  induction m with
  | zero =>
    have h : Subsingleton (ClassAt Avoids 0) := by
      constructor
      intro u v
      exact Subtype.ext ((List.length_eq_zero_iff.mp u.property.1).trans
        (List.length_eq_zero_iff.mp v.property.1).symm)
    rw [zero_mul, pow_zero]
    let : Nonempty (ClassAt Avoids 0) := ⟨⟨[],rfl,by
      intro i j hj
      obtain ⟨hj,b,_⟩ := hj
      simp at b
      omega⟩⟩
    exact Nat.card_unique.le
  | succ m ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (avoids_number_add _ _).trans (Nat.mul_le_mul_right _ ih)

theorem avoids_number_pos (spec : ∀ n, 12 ≤ n → Spectrum n) (k : ℕ) :
    0 < number Avoids k := by
  obtain ⟨w,hw,he⟩ := spec (k+12) (by omega)
  exact Nat.card_pos_iff.mpr ⟨⟨⟨w.take k, by simp [hw], avoids_take he.1 k⟩⟩, inferInstance⟩

theorem Extremal.mem {w : Word} (hw : Extremal w) (c : Letter) : c ∈ w := by
  by_contra h
  apply hw.2 0 (Nat.zero_le _) c
  simp only [put, List.take_zero, List.drop_zero, List.nil_append]
  intro i j bad
  cases i with
  | zero =>
    obtain ⟨hj,_,e⟩ := (atSquare_iff _ _ _).mp bad
    obtain _ | j := j
    · omega
    have he := e c
    have hc : ((w.drop j).take (j+1)).count c = 0 :=
      List.count_eq_zero.mpr fun a => h (List.mem_of_mem_drop (List.mem_of_mem_take a))
    simp [hc] at he
  | succ i =>
    apply hw.1 i j
    rw [atSquare_iff] at bad ⊢
    refine ⟨bad.1, ?_, ?_⟩
    · have b := bad.2.1
      simp only [List.length_cons] at b
      omega
    · simpa [Nat.succ_add] using bad.2.2

theorem atSquare_map_perm (p : Equiv.Perm Letter) (w : Word) (i j : ℕ) :
    AtSquare (w.map p) i j ↔ AtSquare w i j := by
  simp only [atSquare_iff, List.length_map, ← List.map_drop, ← List.map_take]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h c
    simpa only [List.count_map_of_injective _ p p.injective] using h (p c)
  · intro h c
    obtain ⟨a,rfl⟩ := p.surjective c
    simpa only [List.count_map_of_injective _ p p.injective] using h a

theorem put_map_perm (p : Equiv.Perm Letter) (w : Word) (i : ℕ) (c : Letter) :
    put (w.map p) i (p c) = (put w i c).map p := by
  simp [put]

theorem Avoids.map_perm {w : Word} (hw : Avoids w) (p : Equiv.Perm Letter) :
    Avoids (w.map p) := fun i j h => hw i j ((atSquare_map_perm p w i j).mp h)

theorem Extremal.map_perm {w : Word} (hw : Extremal w) (p : Equiv.Perm Letter) :
    Extremal (w.map p) := by
  refine ⟨hw.1.map_perm p, ?_⟩
  intro i hi c bad
  obtain ⟨a,rfl⟩ := p.surjective c
  rw [put_map_perm] at bad
  exact hw.2 i (by simpa using hi) a fun s j h => bad s j ((atSquare_map_perm _ _ _ _).mpr h)

theorem Short.map_perm {w : Word} {b : ℕ} (hw : Short w b) (p : Equiv.Perm Letter) :
    Short (w.map p) b := by
  refine ⟨hw.1.map_perm p, ?_⟩
  intro i hi c
  obtain ⟨a,rfl⟩ := p.surjective c
  rw [put_map_perm]
  obtain ⟨s,j,h,hb⟩ := hw.2 i (by simpa using hi) a
  exact ⟨s,j,(atSquare_map_perm _ _ _ _).mpr h,hb⟩

theorem Spectrum.number_ge {n : ℕ} (hn : Spectrum n) : 24 ≤ number Extremal n := by
  obtain ⟨w,hw,he⟩ := hn
  have h : Nat.card (Equiv.Perm Letter) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [← h]
  apply Nat.card_le_card_of_injective
    (fun p : Equiv.Perm Letter => (⟨w.map p, by simp [hw], he.map_perm p⟩ : ClassAt Extremal n))
  intro p q e
  exact Equiv.ext fun a => List.map_inj_left.mp (congrArg Subtype.val e) a (he.mem a)

-- At length 109*k+1, taking 108 blocks of length k leaves exactly the input length.
theorem avoids_number_growth (spec : ∀ n, 12 ≤ n → Spectrum n)
    (many : ∀ n, 219 ≤ n → let k := (n + 108) / 109
      12 ^ (k - 1) * number Avoids k ≤ number (fun w => Short w 40) n)
    (k : ℕ) (hk : 2 ≤ k) : 12^k ≤ number Avoids k ^ 108 := by
  apply Nat.le_of_mul_le_mul_right _ (avoids_number_pos spec (k+1))
  have h := many (109*k+1) (by omega)
  dsimp only at h
  rw [show (109*k+1+108)/109 = k+1 by omega, Nat.add_sub_cancel] at h
  calc
    _ ≤ number (fun w => Short w 40) (109*k+1) := h
    _ ≤ number Avoids (109*k+1) := number_mono (fun _ hw => hw.1) _
    _ = number Avoids (108*k + (k+1)) := by congr 1; omega
    _ ≤ number Avoids (108*k) * number Avoids (k+1) := avoids_number_add _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (avoids_number_mul _ _)

theorem shortGrowth_of_count (spec : ∀ n, 12 ≤ n → Spectrum n)
    (many : ∀ n, 219 ≤ n → let k := (n + 108) / 109
      12 ^ (k - 1) * number Avoids k ≤ number (fun w => Short w 40) n)
    (n : ℕ) (hn : 219 ≤ n) : ShortGrowth n := by
  let k := (n + 108) / 109
  have hk : 3 ≤ k := by unfold k; omega
  refine ⟨many n hn, ?_⟩
  calc
    12^n ≤ 12^(k*108 + k) := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    _ = (12^k)^108 * 12^k := by rw [Nat.pow_add, Nat.pow_mul]
    _ ≤ (12^k)^108 * number Avoids k ^ 108 :=
      Nat.mul_le_mul_left _ (avoids_number_growth spec many k (by omega))
    _ = (12 * (12 ^ (k - 1) * number Avoids k))^108 := by
      rw [← Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_succ', show (k-1).succ = k by omega]

theorem growth_of_count (spec : ∀ n, 12 ≤ n → Spectrum n)
    (many : ∀ n, 219 ≤ n → let k := (n + 108) / 109
      12 ^ (k - 1) * number Avoids k ≤ number (fun w => Short w 40) n)
    (n : ℕ) (hn : 12 ≤ n) : Growth n := by
  by_cases h : 219 ≤ n
  · have le : number (fun w => Short w 40) n ≤ number Extremal n :=
      number_mono (fun _ hw => Short.extremal hw) _
    exact (shortGrowth_of_count spec many n h).2.trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ((many n h).trans le)) _)
  calc
    12^n ≤ 12^218 := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (12 * 24)^108 := by decide
    _ ≤ (12 * number Extremal n)^108 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (spec n hn).number_ge) _

end ProofLab.Abelian
