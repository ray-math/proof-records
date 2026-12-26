import ProofLab.Erdos1011CycleRelabel

/- A finite permutation and a local bitwise certificate suffice to transport
   masks; no evaluation of the noncomputable encoding is required. -/
theorem erdos1011_relabel_eq_of_bits {s m k : Nat}
    (π : Equiv.Perm (Fin s)) (hk : k < 2 ^ s)
    (h : ∀ v : Fin s, k.testBit (π v).val = m.testBit v.val) :
    erdos1011RelabelMask s π m = k := by
  apply erdos1011_decode_inj (erdos1011_relabel_lt π m) hk
  ext v
  obtain ⟨u, rfl⟩ := π.surjective v
  simp only [erdos1011_mem_decode]
  rw [erdos1011_relabel_testBit, h u]

def erdos1011ExplicitPerm {s : Nat} (f g : Fin s → Fin s)
    (hl : ∀ v, g (f v) = v) (hr : ∀ v, f (g v) = v) : Equiv.Perm (Fin s) :=
  ⟨f, g, hl, hr⟩

instance erdos1011DecidableCyclePullback {s ell : Nat}
    (π : Equiv.Perm (Fin s)) (hle : ell ≤ s) :
    Decidable (Erdos1011CyclePullback π hle) := by
  unfold Erdos1011CyclePullback
  infer_instance

/- Bounded test: one actual rotation of the seven-cycle, fixing vertex 7. -/
def erdos1011Cycle7Rotation : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7] ![6,0,1,2,3,4,5,7]
    (by decide) (by decide)

theorem erdos1011Cycle7Rotation_pullback :
    Erdos1011CyclePullback erdos1011Cycle7Rotation (by decide : 7 ≤ 8) := by decide

theorem erdos1011Cycle7Rotation_inv_pullback :
    Erdos1011CyclePullback erdos1011Cycle7Rotation.symm (by decide : 7 ≤ 8) := by decide

theorem erdos1011Cycle7Rotation_R55 :
    erdos1011RelabelMask 8 erdos1011Cycle7Rotation 55 = 110 := by
  apply erdos1011_relabel_eq_of_bits erdos1011Cycle7Rotation (by decide)
  decide

theorem erdos1011Cycle7Rotation_J21 :
    erdos1011RelabelMask 8 erdos1011Cycle7Rotation 21 = 42 := by
  apply erdos1011_relabel_eq_of_bits erdos1011Cycle7Rotation (by decide)
  decide

#print axioms erdos1011_relabel_eq_of_bits
#print axioms erdos1011Cycle7Rotation_pullback
#print axioms erdos1011Cycle7Rotation_inv_pullback
#print axioms erdos1011Cycle7Rotation_R55
#print axioms erdos1011Cycle7Rotation_J21
