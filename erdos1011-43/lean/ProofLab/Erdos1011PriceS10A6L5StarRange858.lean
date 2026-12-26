import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange858Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange858Table : List Erdos1011PriceWitness := [
  ⟨858, 2, 8, 4, 52⟩,
  ⟨858, 8, 8, 6, 54⟩,
  ⟨858, 10, 8, 6, 86⟩,
  ⟨858, 16, 8, 6, 54⟩,
  ⟨858, 18, 8, 6, 86⟩,
  ⟨858, 64, 8, 8, 54⟩,
  ⟨858, 66, 8, 8, 86⟩,
  ⟨858, 72, 8, 8, 88⟩,
  ⟨858, 74, 8, 8, 106⟩,
  ⟨858, 80, 8, 8, 88⟩,
  ⟨858, 82, 8, 8, 106⟩,
  ⟨858, 256, 8, 8, 54⟩,
  ⟨858, 258, 8, 8, 86⟩,
  ⟨858, 264, 8, 8, 88⟩,
  ⟨858, 266, 8, 8, 106⟩,
  ⟨858, 272, 8, 8, 88⟩,
  ⟨858, 274, 8, 8, 106⟩,
  ⟨858, 320, 6, 10, 86⟩,
  ⟨858, 322, 6, 10, 102⟩,
  ⟨858, 328, 6, 10, 102⟩,
  ⟨858, 330, 6, 10, 108⟩,
  ⟨858, 336, 6, 10, 102⟩,
  ⟨858, 338, 6, 10, 108⟩,
  ⟨858, 512, 8, 8, 54⟩,
  ⟨858, 514, 8, 8, 86⟩,
  ⟨858, 520, 8, 8, 88⟩,
  ⟨858, 522, 8, 8, 106⟩,
  ⟨858, 528, 8, 8, 88⟩,
  ⟨858, 530, 8, 8, 106⟩,
  ⟨858, 576, 6, 10, 86⟩,
  ⟨858, 578, 6, 10, 102⟩,
  ⟨858, 584, 6, 10, 102⟩,
  ⟨858, 586, 6, 10, 108⟩,
  ⟨858, 592, 6, 10, 102⟩,
  ⟨858, 594, 6, 10, 108⟩,
  ⟨858, 768, 6, 10, 86⟩,
  ⟨858, 770, 6, 10, 102⟩,
  ⟨858, 776, 6, 10, 102⟩,
  ⟨858, 778, 6, 10, 108⟩,
  ⟨858, 784, 6, 10, 102⟩,
  ⟨858, 786, 6, 10, 108⟩,
  ⟨858, 832, 4, 12, 94⟩,
  ⟨858, 834, 4, 12, 100⟩,
  ⟨858, 840, 4, 12, 92⟩,
  ⟨858, 842, 4, 12, 90⟩,
  ⟨858, 848, 4, 12, 92⟩,
  ⟨858, 850, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange858Keys : erdos1011PriceS10A6L5StarRange858Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange858Domain 858 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange858Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange858Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange858 {R J : Nat}
    (hR : 858 ≤ R ∧ R < 859) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange858Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange858Keys erdos1011PriceS10A6L5StarRange858Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange858
