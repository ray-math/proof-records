import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange859Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange859Table : List Erdos1011PriceWitness := [
  ⟨859, 1, 6, 6, 52⟩,
  ⟨859, 2, 6, 4, 52⟩,
  ⟨859, 8, 6, 4, 52⟩,
  ⟨859, 9, 6, 6, 84⟩,
  ⟨859, 10, 6, 6, 84⟩,
  ⟨859, 16, 6, 6, 52⟩,
  ⟨859, 18, 6, 6, 84⟩,
  ⟨859, 64, 6, 6, 52⟩,
  ⟨859, 65, 6, 8, 84⟩,
  ⟨859, 66, 6, 6, 84⟩,
  ⟨859, 72, 6, 6, 84⟩,
  ⟨859, 73, 6, 8, 106⟩,
  ⟨859, 74, 6, 8, 106⟩,
  ⟨859, 80, 6, 8, 84⟩,
  ⟨859, 82, 6, 8, 106⟩,
  ⟨859, 256, 6, 6, 52⟩,
  ⟨859, 257, 6, 8, 84⟩,
  ⟨859, 258, 6, 6, 84⟩,
  ⟨859, 264, 6, 6, 84⟩,
  ⟨859, 265, 6, 8, 106⟩,
  ⟨859, 266, 6, 8, 106⟩,
  ⟨859, 272, 6, 8, 84⟩,
  ⟨859, 274, 6, 8, 106⟩,
  ⟨859, 320, 6, 8, 84⟩,
  ⟨859, 321, 4, 10, 106⟩,
  ⟨859, 322, 6, 8, 106⟩,
  ⟨859, 328, 6, 8, 106⟩,
  ⟨859, 329, 4, 10, 116⟩,
  ⟨859, 330, 5, 10, 120⟩,
  ⟨859, 336, 4, 10, 106⟩,
  ⟨859, 338, 4, 10, 116⟩,
  ⟨859, 512, 6, 6, 52⟩,
  ⟨859, 513, 6, 8, 84⟩,
  ⟨859, 514, 6, 6, 84⟩,
  ⟨859, 520, 6, 6, 84⟩,
  ⟨859, 521, 6, 8, 106⟩,
  ⟨859, 522, 6, 8, 106⟩,
  ⟨859, 528, 6, 8, 84⟩,
  ⟨859, 530, 6, 8, 106⟩,
  ⟨859, 576, 6, 8, 84⟩,
  ⟨859, 577, 4, 10, 106⟩,
  ⟨859, 578, 6, 8, 106⟩,
  ⟨859, 584, 6, 8, 106⟩,
  ⟨859, 585, 4, 10, 116⟩,
  ⟨859, 586, 5, 10, 120⟩,
  ⟨859, 592, 4, 10, 106⟩,
  ⟨859, 594, 4, 10, 116⟩,
  ⟨859, 768, 6, 8, 84⟩,
  ⟨859, 769, 4, 10, 106⟩,
  ⟨859, 770, 6, 8, 106⟩,
  ⟨859, 776, 6, 8, 106⟩,
  ⟨859, 777, 4, 10, 116⟩,
  ⟨859, 778, 5, 10, 120⟩,
  ⟨859, 784, 4, 10, 106⟩,
  ⟨859, 786, 4, 10, 116⟩,
  ⟨859, 832, 4, 10, 104⟩,
  ⟨859, 833, 4, 12, 110⟩,
  ⟨859, 834, 4, 10, 114⟩,
  ⟨859, 840, 4, 10, 114⟩,
  ⟨859, 841, 4, 12, 112⟩,
  ⟨859, 842, 4, 12, 120⟩,
  ⟨859, 848, 4, 12, 110⟩,
  ⟨859, 850, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange859Keys : erdos1011PriceS10A6L5StarRange859Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange859Domain 859 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange859Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange859Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange859 {R J : Nat}
    (hR : 859 ≤ R ∧ R < 860) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange859Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange859Keys erdos1011PriceS10A6L5StarRange859Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange859
