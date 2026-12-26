import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange923Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange923Table : List Erdos1011PriceWitness := [
  ⟨923, 1, 6, 6, 52⟩,
  ⟨923, 2, 6, 4, 52⟩,
  ⟨923, 8, 6, 4, 52⟩,
  ⟨923, 9, 6, 6, 84⟩,
  ⟨923, 10, 6, 6, 84⟩,
  ⟨923, 16, 6, 6, 52⟩,
  ⟨923, 18, 6, 6, 84⟩,
  ⟨923, 128, 6, 6, 52⟩,
  ⟨923, 129, 6, 8, 84⟩,
  ⟨923, 130, 6, 6, 84⟩,
  ⟨923, 136, 6, 6, 84⟩,
  ⟨923, 137, 6, 8, 106⟩,
  ⟨923, 138, 6, 8, 106⟩,
  ⟨923, 144, 6, 8, 84⟩,
  ⟨923, 146, 6, 8, 106⟩,
  ⟨923, 256, 6, 6, 52⟩,
  ⟨923, 257, 6, 8, 84⟩,
  ⟨923, 258, 6, 6, 84⟩,
  ⟨923, 264, 6, 6, 84⟩,
  ⟨923, 265, 6, 8, 106⟩,
  ⟨923, 266, 6, 8, 106⟩,
  ⟨923, 272, 6, 8, 84⟩,
  ⟨923, 274, 6, 8, 106⟩,
  ⟨923, 384, 6, 8, 84⟩,
  ⟨923, 385, 4, 10, 106⟩,
  ⟨923, 386, 6, 8, 106⟩,
  ⟨923, 392, 6, 8, 106⟩,
  ⟨923, 393, 4, 10, 116⟩,
  ⟨923, 394, 5, 10, 120⟩,
  ⟨923, 400, 4, 10, 106⟩,
  ⟨923, 402, 4, 10, 116⟩,
  ⟨923, 512, 6, 6, 52⟩,
  ⟨923, 513, 6, 8, 84⟩,
  ⟨923, 514, 6, 6, 84⟩,
  ⟨923, 520, 6, 6, 84⟩,
  ⟨923, 521, 6, 8, 106⟩,
  ⟨923, 522, 6, 8, 106⟩,
  ⟨923, 528, 6, 8, 84⟩,
  ⟨923, 530, 6, 8, 106⟩,
  ⟨923, 640, 6, 8, 84⟩,
  ⟨923, 641, 4, 10, 106⟩,
  ⟨923, 642, 6, 8, 106⟩,
  ⟨923, 648, 6, 8, 106⟩,
  ⟨923, 649, 4, 10, 116⟩,
  ⟨923, 650, 5, 10, 120⟩,
  ⟨923, 656, 4, 10, 106⟩,
  ⟨923, 658, 4, 10, 116⟩,
  ⟨923, 768, 6, 8, 84⟩,
  ⟨923, 769, 4, 10, 106⟩,
  ⟨923, 770, 6, 8, 106⟩,
  ⟨923, 776, 6, 8, 106⟩,
  ⟨923, 777, 4, 10, 116⟩,
  ⟨923, 778, 5, 10, 120⟩,
  ⟨923, 784, 4, 10, 106⟩,
  ⟨923, 786, 4, 10, 116⟩,
  ⟨923, 896, 4, 10, 104⟩,
  ⟨923, 897, 4, 12, 110⟩,
  ⟨923, 898, 4, 10, 114⟩,
  ⟨923, 904, 4, 10, 114⟩,
  ⟨923, 905, 4, 12, 112⟩,
  ⟨923, 906, 4, 12, 120⟩,
  ⟨923, 912, 4, 12, 110⟩,
  ⟨923, 914, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange923Keys : erdos1011PriceS10A6L5StarRange923Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange923Domain 923 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange923Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange923Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange923 {R J : Nat}
    (hR : 923 ≤ R ∧ R < 924) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange923Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange923Keys erdos1011PriceS10A6L5StarRange923Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange923
