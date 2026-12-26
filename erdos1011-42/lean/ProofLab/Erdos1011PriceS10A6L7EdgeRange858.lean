import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange858Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange858Table : List Erdos1011PriceWitness := [
  ⟨858, 2, 8, 4, 50⟩,
  ⟨858, 8, 8, 6, 52⟩,
  ⟨858, 10, 8, 6, 84⟩,
  ⟨858, 16, 8, 6, 52⟩,
  ⟨858, 18, 8, 6, 82⟩,
  ⟨858, 64, 8, 4, 50⟩,
  ⟨858, 66, 8, 6, 80⟩,
  ⟨858, 72, 8, 6, 82⟩,
  ⟨858, 74, 8, 6, 100⟩,
  ⟨858, 80, 8, 6, 84⟩,
  ⟨858, 82, 8, 6, 100⟩,
  ⟨858, 256, 8, 8, 52⟩,
  ⟨858, 258, 6, 8, 82⟩,
  ⟨858, 264, 6, 8, 82⟩,
  ⟨858, 266, 6, 8, 98⟩,
  ⟨858, 272, 6, 8, 82⟩,
  ⟨858, 274, 6, 8, 96⟩,
  ⟨858, 320, 6, 8, 82⟩,
  ⟨858, 322, 6, 8, 96⟩,
  ⟨858, 328, 6, 8, 96⟩,
  ⟨858, 330, 6, 8, 102⟩,
  ⟨858, 336, 6, 8, 98⟩,
  ⟨858, 338, 6, 8, 102⟩,
  ⟨858, 512, 8, 8, 52⟩,
  ⟨858, 514, 6, 8, 82⟩,
  ⟨858, 520, 6, 8, 82⟩,
  ⟨858, 522, 6, 8, 98⟩,
  ⟨858, 528, 6, 8, 82⟩,
  ⟨858, 530, 6, 8, 96⟩,
  ⟨858, 576, 6, 8, 82⟩,
  ⟨858, 578, 6, 8, 96⟩,
  ⟨858, 584, 6, 8, 96⟩,
  ⟨858, 586, 6, 8, 102⟩,
  ⟨858, 592, 6, 8, 98⟩,
  ⟨858, 594, 6, 8, 102⟩,
  ⟨858, 768, 6, 10, 74⟩,
  ⟨858, 770, 4, 10, 90⟩,
  ⟨858, 776, 4, 10, 84⟩,
  ⟨858, 778, 4, 10, 90⟩,
  ⟨858, 784, 4, 10, 84⟩,
  ⟨858, 786, 4, 10, 88⟩,
  ⟨858, 832, 4, 10, 90⟩,
  ⟨858, 834, 4, 10, 94⟩,
  ⟨858, 840, 4, 10, 88⟩,
  ⟨858, 842, 4, 10, 88⟩,
  ⟨858, 848, 4, 10, 90⟩,
  ⟨858, 850, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange858Keys : erdos1011PriceS10A6L7EdgeRange858Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange858Domain 858 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange858Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange858Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange858 {R J : Nat}
    (hR : 858 ≤ R ∧ R < 859) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange858Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange858Keys erdos1011PriceS10A6L7EdgeRange858Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange858
