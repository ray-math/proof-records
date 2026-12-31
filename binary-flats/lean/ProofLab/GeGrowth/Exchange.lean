import ProofLab.GeGrowth.Pattern

/-! # Counting on the anchor and its one-exchange neighbours -/

namespace ProofLab.GeGrowth
noncomputable section
open Finset Filter Topology Real

variable {E : Type} [DecidableEq E] [Fintype E] {n : ℕ} {S : Finset E}

def readWord (S : Finset E) (r : Fin n → Finset E) := letter S ∘ r

/-- Ordered independent tuples with the same labelled closure and histogram.
The only labels whose support words must identify their points are the anchor. -/
structure Batch (E : Type) [DecidableEq E] [Fintype E] (n : ℕ) where
  m : ℕ
  pos : 0 < m
  rows : Fin m → Fin n → Finset E
  same : ∀ x z, law (rows x) = law (rows z)

namespace Batch
variable (B : Batch E n)

def first := B.rows ⟨0, B.pos⟩

theorem fixed_occ (hn : 0 < n) (x : Fin B.m) (S A : Finset E) :
    occ (B.rows x) S A = occ B.first S A := by
  have he := congrArg (fun f => mass f S A) (B.same x ⟨0, B.pos⟩)
  change mass (law (B.rows x)) S A = mass (law B.first) S A at he
  rw [law_mass, law_mass] at he
  have h' := congrArg (fun t : ℝ => t * n) he
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simpa only [div_mul_cancel₀ _ hn', Nat.cast_inj] using h'

/-- Finite encoding cost. The key names the actual incoming point. At most
R tuples can yield the same key and the same common anchor word. -/
structure Reading (B : Batch E n) (S : Finset E) (testBit : Finset E → Bool)
    (err : ℝ) where
  K : ℕ
  R : ℕ
  key : Fin B.m → Fin K
  sameTag : ∀ x z, key x = key z → ∀ i, testBit (B.rows x i) = testBit (B.rows z i)
  cost : ∀ y w, #{x | key x = y ∧ readWord S (B.rows x) = w} ≤ R
  room : (n:ℝ) * log (Fintype.card (Alphabet S)) + log R + log K ≤ log B.m + n * err

/-- A representative coordinate word is enough to fix a whole tagged type. -/
theorem select_words {testBit : Finset E → Bool} {err : ℝ}
    (c : Reading B S testBit err) :
    ∃ z : Fin B.m, ∃ W : Finset (Fin n → Alphabet S), W.Nonempty ∧
      (n:ℝ) * log (Fintype.card (Alphabet S)) ≤ log W.card + n * err ∧
      ∀ w ∈ W, ∃ x, c.key x = c.key z ∧ readWord S (B.rows x) = w := by
  have : Nonempty (Fin B.m) := ⟨⟨0, B.pos⟩⟩
  obtain ⟨y, W, hW, hcard, hword⟩ :=
    fixed_fiber c.key (fun x => readWord S (B.rows x)) c.R c.cost
  obtain ⟨w, hw⟩ := id hW
  obtain ⟨z, hz, _⟩ := hword w hw
  refine ⟨z, W, hW, ?_, by rw [hz]; exact hword⟩
  simp only [Fintype.card_fin] at hcard
  have hm : (0:ℝ) < B.m := by exact_mod_cast B.pos
  have h' : (B.m:ℝ) ≤ (c.R:ℝ) * W.card * c.K := by exact_mod_cast hcard
  have hs : (0:ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hK : (0:ℝ) < c.K := by exact_mod_cast Nat.zero_lt_of_lt y.isLt
  have hr : 0 < c.R := Nat.pos_of_ne_zero fun e => by rw [e] at hcard; simp at hcard; exact B.pos.ne hcard.symm
  have hh := Real.log_le_log hm h'
  rw [Real.log_mul (by positivity) hK.ne', Real.log_mul (by positivity) hs.ne'] at hh
  linarith [c.room]

end Batch

variable {l : ℕ → ℕ} {p : Finset E → ℝ} {b : ∀ k, Batch E (l k)}
    {err : ℕ → ℝ}

theorem mass_limit_eq (hl : ∀ k, 0 < l k) (he : Tendsto err atTop (𝓝 0))
    (ht : Tendsto (fun k => law (b k).first) atTop (𝓝 p))
    {testBit : Finset E → Bool} {U V : Finset E}
    (codes : ∀ k, Nonempty (Batch.Reading (b k) S testBit (err k)))
    {A A' : Finset E} (ha : A ⊆ S) (ha' : A' ⊆ S)
    (hmap : ∀ k x, hits (testBit ∘ (b k).rows x) (readWord S ((b k).rows x)) (symbol ha)
      = occ ((b k).rows x) U V)
    {V' : Finset E}
    (hmap' : ∀ k x, hits (testBit ∘ (b k).rows x) (readWord S ((b k).rows x)) (symbol ha')
      = occ ((b k).rows x) U V') :
    mass p U V = mass p U V' := by
  refine frequency_limit (a := symbol ha) (b := symbol ha') he
    (tendsto_mass ht U V) (tendsto_mass ht U V') hl ?_
  intro k
  obtain ⟨c⟩ := codes k
  obtain ⟨z,W,hW,hr,hw⟩ := (b k).select_words c
  refine ⟨testBit ∘ (b k).rows z, W, hW, hr, ?_⟩
  intro w h
  obtain ⟨x, hx, rfl⟩ := hw w h
  have hh : testBit ∘ (b k).rows z = testBit ∘ (b k).rows x :=
    funext (c.sameTag z x hx.symm)
  rw [hh, hmap, hmap', (b k).fixed_occ (hl k) x, (b k).fixed_occ (hl k) x]
  exact ⟨rfl, rfl⟩

theorem anchor_mass (hl : ∀ k, 0 < l k) (he : Tendsto err atTop (𝓝 0))
    (ht : Tendsto (fun k => law (b k).first) atTop (𝓝 p))
    (codes : ∀ k, Nonempty (Batch.Reading (b k) S (fun _ => true) (err k)))
    (A : Finset E) (ha : A ⊆ S) :
    mass p S A = mass p S ∅ :=
  mass_limit_eq hl he ht codes ha (empty_subset _)
    (fun _ _ => hits_all _ ha) (fun _ _ => hits_all _ (empty_subset _))

theorem neighbor_mass (hl : ∀ k, 0 < l k) (he : Tendsto err atTop (𝓝 0))
    (ht : Tendsto (fun k => law (b k).first) atTop (𝓝 p))
    {y : E} (hy : y ∉ S) (bit : Bool)
    (codes : ∀ k, Nonempty (Batch.Reading (b k) S
      (fun x => decide (y ∈ x) == bit) (err k)))
    (A : Finset E) (ha : A ⊆ S) :
    mass p (insert y S) (tagged bit y A) = mass p (insert y S) (tagged bit y ∅) :=
  mass_limit_eq hl he ht codes ha (empty_subset _)
    (fun _ _ => hits_tagged _ ha bit hy) (fun _ _ => hits_tagged _ (empty_subset _) bit hy)

end
end ProofLab.GeGrowth
